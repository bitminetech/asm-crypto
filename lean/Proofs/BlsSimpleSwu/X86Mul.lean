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
open Crypto.BlsG2Uncompress.X86_64 (MulRoom MulCall mul_pair)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {off : Nat} {ev : List Event}

inductive Times where
  | scale | timesA | exceptionX | ratio | normalX | secondX

def Times.site : Times → CallSite
  | .scale => .scale
  | .timesA => .timesA
  | .exceptionX => .exceptionX
  | .ratio => .ratio
  | .normalX => .normalX
  | .secondX => .secondX

def Times.lhs : Times → Operand
  | .scale => .coeff 2
  | .timesA => .coeff 2
  | .exceptionX => .coeff 1
  | .ratio => .work 4
  | .normalX => .work 8
  | .secondX => .work 1

def Times.rhs : Times → Operand
  | .scale => .work 0
  | .timesA => .coeff 0
  | .exceptionX => .work 8
  | .ratio => .work 7
  | .normalX => .work 7
  | .secondX => .work 3

def Times.target : Times → Fin 9
  | .scale => 1
  | .timesA => 7
  | .exceptionX => 3
  | .ratio => 8
  | .normalX => 3
  | .secondX => 5

theorem Times.separate (op : Times) :
    Operand.work op.target ≠ op.lhs ∧ Operand.work op.target ≠ op.rhs := by
  cases op <;> decide

variable {op : Times}

structure MulReady (base : Val) (origin current : Cpu) (op : Times) : Prop extends
    LocalState base origin current op.site.start where
  lhs : reduced (value origin current op.lhs)
  rhs : reduced (value origin current op.rhs)

def Times.result (op : Times) (origin current : Cpu) :=
  product (value origin current op.lhs) (value origin current op.rhs)

private theorem mul_result (a b : BlsFp2Add.Coefficients)
    (left : reduced a.values) (right : reduced b.values) :
    BlsFp2MulStandard.ethlibReference a.bytes b.bytes = product a.values b.values := by
  simp only [BlsFp2MulStandard.ethlibReference, BlsFp2Add.Coefficients.bytes, ofLE_words]
  change fromFp2 (toFp2 a.values * toFp2 b.values) = _
  rw [fp2_mul, encode_decode _ left, encode_decode _ right]

theorem AtChild.mul_lhs (h : AtChild fast base op.site a s t) :
    t.regs.get .rdi = op.lhs.addr (layout a) := by
  rw [h.first]
  cases op <;> simp (config := {decide := true}) [Times.site, Times.lhs, CallSite.first,
    source, Regs.get_set_ne, Operand.addr, Operand.region, Layout.tableArea, Layout.workArea,
    regionSlice, layout]

theorem AtChild.mul_rhs (h : AtChild fast base op.site a s t) :
    t.regs.get .rsi = op.rhs.addr (layout a) := by
  rw [h.second]
  cases op <;> simp (config := {decide := true}) [Times.site, Times.rhs, CallSite.second,
    source, Regs.get_set_ne, Operand.addr, Operand.region, Layout.tableArea, Layout.workArea,
    regionSlice, layout]

theorem AtChild.mul_target (h : AtChild fast base op.site a s t) :
    t.regs.get .rdx = (Operand.work op.target).addr (layout a) := by
  rw [h.third (by cases op <;> simp [Times.site])]
  cases op <;> simp (config := {decide := true}) [Times.site, Times.target, CallSite.third,
    source, Regs.get_set_ne, Operand.addr, Operand.region,  Layout.workArea,
    regionSlice, layout]

theorem Invoke.mul_resources (h : Invoke fast base op.site ra a s ev t)
    (room : MulRoom fast ra (slots fast base op.site a))
    (g : Geometry a) (ready : MulReady base a s op) :
    ∃ c : BlsFp2MulStandard.X86_64.Resources fast (op.site.target fast base),
      c.authority = ra ∧ c.cpu = t := by
  apply room.enter h.child.args (h.child.third_slot (by cases op <;> simp [Times.site])) h.child.step.live h.kept _ _ h.link
  · change (readFp2 (byteView t.mem) (t.regs.get .rdi)).canonical
    rw [h.child.mul_lhs, h.child.read g]
    exact ready.lhs
  · change (readFp2 (byteView t.mem) (t.regs.get .rsi)).canonical
    rw [h.child.mul_rhs, h.child.read g]
    exact ready.rhs

theorem AtChild.mul_public (h : AtChild fast base op.site a s u)
    (k : AtChild fast base op.site b t v) (same : SamePublic a b) :
    BlsFp2MulStandard.X86_64.SamePublic u v := by
  refine ⟨h.step.pc.trans k.step.pc.symm, ?_, ?_, ?_, ?_, h.step.link.trans k.step.link.symm⟩
  · rw [h.stack,k.stack,same.work]
  · rw [h.mul_target,k.mul_target,same.layout_eq]
  · rw [h.mul_rhs,k.mul_rhs,same.layout_eq]
  · rw [h.mul_lhs,k.mul_lhs,same.layout_eq]

theorem mul_done {e : List Event} (g : Geometry a) (r : MulReady base a s op)
    (h : Invoke fast base op.site ra a s ev t)
    (call : MulCall fast (op.site.target fast base) ra t e u) :
    Path fast base ra s (ev ++ e) u ∧ Wrote base a s u op.site op.target (op.result a s) := by
  have part : Piece fast base (BlsFp2MulStandard.X86_64.family fast (op.site.target fast base)) := by
    cases op <;> exact .mul
  refine ⟨(Path.wrapper h.path).append (.linked part call.path), r.toLocalState.write g h.child call.frame ?_ ?_⟩
  · have res := call.value
    rw [h.child.mul_lhs, h.child.mul_rhs, h.child.mul_target, h.child.read g op.lhs, h.child.read g op.rhs] at res
    rw [mul_result _ _ r.lhs r.rhs] at res
    exact values_from_bytes (product_reduced _ _) res
  · intro p away other
    apply call.outside p
    rintro (dst | spill)
    · apply other
      rw [Operand.area]
      change (Region.mk (t.regs.get .rdx) 96).Contains p at dst
      rw [h.child.mul_target] at dst
      exact dst
    · exact away (h.child.spill g 312 (by decide) spill)

theorem paired_mul (ga : Gate fast base ra a) (gb : Gate fast base rb b) (same : SamePublic a b)
    (left : MulRoom fast ra (slots fast base op.site a)) (right : MulRoom fast rb (slots fast base op.site b))
    (ha : MulReady base a s op) (hb : MulReady base b t op) :
    ∃ events outA outB, events.length ≤ 4 + BlsFp2MulStandard.X86_64.traceCount fast ∧
      Path fast base ra s events outA ∧ Path fast base rb t events outB ∧
      Wrote base a s outA op.site op.target (op.result a s) ∧
      Wrote base b t outB op.site op.target (op.result b t) := by
  obtain ⟨front,u,v,len,h,k⟩ := paired_invoke ha.toLocalState hb.toLocalState ga gb same
  obtain ⟨c,rfl,rfl⟩ := h.mul_resources left ga.geometry ha
  obtain ⟨d,rfl,rfl⟩ := k.mul_resources right gb.geometry hb
  obtain ⟨trail,m,n,count,l,r⟩ := mul_pair c d (h.child.mul_public k.child same)
  obtain ⟨pa,sa⟩ := mul_done ga.geometry ha h l
  obtain ⟨pb,sb⟩ := mul_done gb.geometry hb k r
  refine ⟨_, _, _, ?_, pa, pb, sa, sb⟩
  rw [List.length_append, count]
  exact Nat.add_le_add_right len _

#print axioms Times.separate
#print axioms AtChild.mul_lhs
#print axioms AtChild.mul_rhs
#print axioms AtChild.mul_target
#print axioms Invoke.mul_resources
#print axioms AtChild.mul_public
#print axioms mul_done
#print axioms paired_mul

end Crypto.BlsSimpleSwu.X86_64
