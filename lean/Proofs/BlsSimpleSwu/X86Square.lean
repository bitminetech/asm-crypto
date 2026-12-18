import Proofs.BlsSimpleSwu.X86Path

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp6Mul (product reduced fp2_mul toFp2 fromFp2 product_reduced)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsG2Uncompress.X86_64 (SquareRoom SquareCall square_pair)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {off : Nat} {ev : List Event}

inductive Square where
  | input | scaled

def Square.site : Square → CallSite
  | .input => .squareU
  | .scaled => .squareZ

def Square.source : Square → Operand
  | .input => .input
  | .scaled => .work 1

def Square.target : Square → Fin 9
  | .input => 0
  | .scaled => 2

theorem Square.separate (op : Square) : Operand.work op.target ≠ op.source := by
  cases op <;> decide

variable {op : Square}

structure SquareReady (base : Val) (origin current : Cpu) (op : Square) : Prop extends
    LocalState base origin current op.site.start where
  canonical : reduced (value origin current op.source)

private theorem square_result (x : BlsFp2Add.Coefficients) (canonical : reduced x.values) :
    BlsFp2SquareStandard.ethlibReference x.bytes = product x.values x.values := by
  simp only [BlsFp2SquareStandard.ethlibReference, BlsFp2Add.Coefficients.bytes,
    BlsFpNeg.ofLE_words, fp2_mul]
  change product (BlsFp6Mul.fromFp2 (BlsFp6Mul.toFp2 x.values))
    (BlsFp6Mul.fromFp2 (BlsFp6Mul.toFp2 x.values)) = _
  rw [encode_decode _ canonical]

def Square.result (op : Square) (origin current : Cpu) :=
  let x := value origin current op.source
  product x x

theorem AtChild.square_source (h : AtChild fast base op.site a s t) :
    t.regs.get .rdi = op.source.addr (layout a) := by
  rw [h.first]
  cases op <;> simp (config := {decide := true}) [Square.site, Square.source, CallSite.first,
    source, Regs.get_set_ne, Operand.addr, Operand.region, Layout.inputArea, Layout.workArea,
    regionSlice, layout]

theorem AtChild.square_target (h : AtChild fast base op.site a s t) :
    t.regs.get .rsi = (Operand.work op.target).addr (layout a) := by
  rw [h.second]
  cases op <;> simp (config := {decide := true}) [Square.site, Square.target, CallSite.second,
    source, Regs.get_set_ne, Operand.addr, Operand.region,  Layout.workArea,
    regionSlice, layout]

theorem Invoke.square_resources (h : Invoke fast base op.site ra a s ev t)
    (room : SquareRoom fast ra (slots fast base op.site a))
    (g : Geometry a) (ready : SquareReady base a s op) :
    ∃ c : BlsFp2SquareStandard.X86_64.Resources fast (op.site.target fast base),
      c.authority = ra ∧ c.cpu = t := by
  apply room.enter h.child.args h.child.step.live h.kept _ h.link
  · change (readFp2 (byteView t.mem) (t.regs.get .rdi)).canonical
    rw [h.child.square_source, h.child.read g]
    exact ready.canonical

theorem AtChild.square_public (h : AtChild fast base op.site a s u)
    (k : AtChild fast base op.site b t v) (same : SamePublic a b) :
    BlsFp2SquareStandard.X86_64.SamePublic u v := by
  refine ⟨h.step.pc.trans k.step.pc.symm, ?_, ?_, ?_, h.step.link.trans k.step.link.symm⟩
  · rw [h.stack,k.stack,same.work]
  · rw [h.square_target,k.square_target,same.layout_eq]
  · rw [h.square_source,k.square_source,same.layout_eq]

theorem square_done {e : List Event} (g : Geometry a) (r : SquareReady base a s op)
    (h : Invoke fast base op.site ra a s ev t)
    (call : SquareCall fast (op.site.target fast base) ra t e u) :
    Path fast base ra s (ev ++ e) u ∧ Wrote base a s u op.site op.target (op.result a s) := by
  have part : Piece fast base (BlsFp2SquareStandard.X86_64.family fast (op.site.target fast base)) := by
    cases op <;> exact .square
  refine ⟨(Path.wrapper h.path).append (.linked part call.path), r.toLocalState.write g h.child call.frame ?_ ?_⟩
  · have res := call.value
    rw [h.child.square_source, h.child.square_target, h.child.read g op.source] at res
    rw [square_result _ r.canonical] at res
    exact values_from_bytes (product_reduced _ _) res
  · intro p away other
    apply call.outside p
    rintro (dst | spill)
    · apply other
      rw [Operand.area]
      change (Region.mk (t.regs.get .rsi) 96).Contains p at dst
      rw [h.child.square_target] at dst
      exact dst
    · exact away (h.child.spill g 312 (by decide) spill)

theorem paired_square (ga : Gate fast base ra a) (gb : Gate fast base rb b) (same : SamePublic a b)
    (left : SquareRoom fast ra (slots fast base op.site a)) (right : SquareRoom fast rb (slots fast base op.site b))
    (ha : SquareReady base a s op) (hb : SquareReady base b t op) :
    ∃ events outA outB, events.length ≤ 4 + BlsFp2SquareStandard.X86_64.traceCount fast ∧
      Path fast base ra s events outA ∧ Path fast base rb t events outB ∧
      Wrote base a s outA op.site op.target (op.result a s) ∧
      Wrote base b t outB op.site op.target (op.result b t) := by
  obtain ⟨front,u,v,len,h,k⟩ := paired_invoke ha.toLocalState hb.toLocalState ga gb same
  obtain ⟨c,rfl,rfl⟩ := h.square_resources left ga.geometry ha
  obtain ⟨d,rfl,rfl⟩ := k.square_resources right gb.geometry hb
  obtain ⟨trail,m,n,count,l,r⟩ := square_pair c d (h.child.square_public k.child same)
  obtain ⟨pa,sa⟩ := square_done ga.geometry ha h l
  obtain ⟨pb,sb⟩ := square_done gb.geometry hb k r
  refine ⟨_, _, _, ?_, pa, pb, sa, sb⟩
  rw [List.length_append, count]
  exact Nat.add_le_add_right len _

#print axioms Square.separate
#print axioms AtChild.square_source
#print axioms AtChild.square_target
#print axioms Invoke.square_resources
#print axioms AtChild.square_public
#print axioms square_done
#print axioms paired_square

end Crypto.BlsSimpleSwu.X86_64
