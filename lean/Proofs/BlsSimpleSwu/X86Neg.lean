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
open Crypto.BlsFp6Mul (Pair reduced)
open Crypto.BlsFp2NegStandard.X86_64 (destination left)
open Crypto.BlsG2Uncompress.X86_64 (NegRoom NegCall neg_pair Preserved)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {off : Nat} {ev : List Event}

inductive Negation where
  | constantB | rootY

def Negation.site : Negation → CallSite
  | .constantB => .negB
  | .rootY => .negY

def Negation.source : Negation → Operand
  | .constantB => .coeff 1
  | .rootY => .work 6

def outputY (s : Cpu) := regionSlice (output s) 96 96

def Negation.dest (op : Negation) (origin : Cpu) : Region :=
  match op with
  | .constantB => (Operand.work 4).region (layout origin)
  | .rootY => outputY origin

theorem negate_reduced (x : Pair) : reduced (negate x) :=
  ⟨BlsFpNeg.reference_canonical _, BlsFpNeg.reference_canonical _⟩

def Negation.result (op : Negation) (origin current : Cpu) :=
  negate (value origin current op.source)



variable {op : Negation}

structure NegReady (fast : Bool) (base : Val) (ra : Authority) (a s : Cpu) (op : Negation) : Prop where
  cursor : Cursor base a s op.site.start
  preserved : Preserved ra a s
  canonical : reduced (value a s op.source)

structure NegResult (base : Val) (a s t : Cpu) (op : Negation) : Prop where
  cursor : Cursor base a t (op.site.offset + 5)
  result : (readFp2 (byteView t.mem) (op.dest a).base).values = op.result a s
  keep : ∀ p, ¬(layout a).child.Contains p → ¬(op.dest a).Contains p → t.mem.read p = s.mem.read p

theorem NegReady.loaded (h : NegReady fast base ra a s op) (g : Gate fast base ra a) :
    Crypto.X86_64.FieldReplay.loaded (instructions fast) base s :=
  fun j hj => (congrArg UInt8.ofBitVec (h.preserved _ (g.code.separate _ (g.code.code j hj).2))).trans
    (g.image j hj)

theorem NegReady.invoke (h : NegReady fast base ra a s op) (g : Gate fast base ra a)
    (path : LinkedReplay (profileWrapperFamily fast base) ra s ev (entered fast op.site s)) :
    Invoke fast base op.site ra a s ev (entered fast op.site s) := by
  have entry := entered_effect op.site h.cursor.pc h.cursor.live (g.target op.site)
  exact ⟨path, ⟨h.cursor,entry⟩, h.preserved.trans (BlsG2Uncompress.X86_64.preserved path),
    by rw [entry.link]; exact g.link op.site⟩

theorem AtChild.neg_source (h : AtChild fast base op.site a s t) :
    t.regs.get .rdi = op.source.addr (layout a) := by
  rw [h.first]
  cases op <;> simp (config := {decide := true}) [Negation.site, Negation.source, CallSite.first,
    source, Regs.get_set_ne, Operand.addr, Operand.region, Layout.tableArea, Layout.workArea,
    regionSlice, layout]

theorem AtChild.neg_dest (h : AtChild fast base op.site a s t) :
    destination t = op.dest a := by
  rw [destination,h.second]
  cases op <;> simp (config := {decide := true}) [Negation.site, Negation.dest, CallSite.second,
    source, Regs.get_set_ne, Operand.region, Layout.workArea, regionSlice, layout, outputY]

theorem Invoke.neg_ready (h : Invoke fast base op.site ra a s ev t)
    (room : NegRoom ra (slots fast base op.site a)) (g : Geometry a)
    (ready : NegReady fast base ra a s op) :
    BlsG2Uncompress.X86_64.NegReady (op.site.target fast base) ra t := by
  apply room.enter h.child.args h.child.step.live h.kept h.link
  rw [h.child.neg_source,h.child.read g]
  simp only [BlsG2Neg.ValidCoordinate,BlsFpNeg.Valid,BlsFp2Add.Coefficients.bytes,BlsFpNeg.ofLE_words]
  exact ready.canonical

theorem AtChild.neg_public (h : AtChild fast base op.site a s u)
    (k : AtChild fast base op.site b t v) (same : SamePublic a b) :
    BlsFp2NegStandard.X86_64.SamePublic u v := by
  refine ⟨h.step.pc.trans k.step.pc.symm, ?_, ?_, ?_, h.step.link.trans k.step.link.symm⟩
  · rw [h.stack,k.stack,same.work]
  · rw [h.neg_dest,k.neg_dest]
    cases op <;> simp [Negation.dest,same.layout_eq,outputY,output,same.outputAddress]
  · rw [left,left,h.neg_source,k.neg_source,same.layout_eq]

theorem neg_done {e : List Event} (g : Geometry a)
    (h : Invoke fast base op.site ra a s ev t)
    (call : NegCall (op.site.target fast base) ra t e u) :
    Path fast base ra s (ev ++ e) u ∧ NegResult base a s u op := by
  have part : Piece fast base (BlsG2Uncompress.X86_64.negFamily (op.site.target fast base)) := by
    cases op <;> exact .neg
  refine ⟨(Path.wrapper h.path).append (.linked part call.path),h.child.returned call.frame,?_,?_⟩
  · have res := call.value
    have dest : t.regs.get .rsi = (op.dest a).base := congrArg Region.base h.child.neg_dest
    rw [h.child.neg_source, dest, h.child.read g, BlsG2Uncompress.bytes_of_values (x := readFp2 (byteView s.mem) _) rfl] at res
    exact values_from_bytes (negate_reduced (value a s op.source)) res
  · intro p away other
    refine (call.outside p ?_ (fun hit => away (h.child.spill g 64 (by decide) hit))).trans
      (h.child.outside g p away)
    rw [h.child.neg_dest]
    exact other

theorem paired_neg (ga : Gate fast base ra a) (gb : Gate fast base rb b) (same : SamePublic a b)
    (left : NegRoom ra (slots fast base op.site a)) (right : NegRoom rb (slots fast base op.site b))
    (ha : NegReady fast base ra a s op) (hb : NegReady fast base rb b t op) :
    ∃ events outA outB, events.length ≤ 4 + 97 ∧
      Path fast base ra s events outA ∧ Path fast base rb t events outB ∧
      NegResult base a s outA op ∧ NegResult base b t outB op := by
  obtain ⟨front,p,q,len⟩ := invoke_paired op.site ha.cursor.pc hb.cursor.pc ha.cursor.live hb.cursor.live
    (ha.cursor.stack.trans (same.work.trans hb.cursor.stack.symm)) (ha.loaded ga) (hb.loaded gb) ga.code gb.code
    (ga.ready ha.cursor) (gb.ready hb.cursor)
  have h := ha.invoke ga p
  have k := hb.invoke gb q
  obtain ⟨trail,m,n,count,l,r⟩ := neg_pair (h.neg_ready left ga.geometry ha)
    (k.neg_ready right gb.geometry hb) (h.child.neg_public k.child same)
  obtain ⟨pa,sa⟩ := neg_done ga.geometry h l
  obtain ⟨pb,sb⟩ := neg_done gb.geometry k r
  refine ⟨_, _, _, ?_, pa, pb, sa, sb⟩
  rw [List.length_append, count]
  exact Nat.add_le_add_right len _

#print axioms negate_reduced
#print axioms NegReady.loaded
#print axioms NegReady.invoke
#print axioms AtChild.neg_source
#print axioms AtChild.neg_dest
#print axioms Invoke.neg_ready
#print axioms AtChild.neg_public
#print axioms neg_done
#print axioms paired_neg

end Crypto.BlsSimpleSwu.X86_64
