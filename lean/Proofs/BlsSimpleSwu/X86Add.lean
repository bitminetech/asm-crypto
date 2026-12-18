import Proofs.BlsSimpleSwu.X86AddRoom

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
open Crypto.BlsFp6Mul (add reduced fp2_add toFp2 fromFp2 add_reduced)
open Crypto.BlsG2Uncompress.X86_64 (AddCall add_pair)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

structure AddReady (base : Val) (a s : Cpu) : Prop extends LocalState base a s CallSite.denom.start where
  lhs : reduced (value a s (.work 2))
  rhs : reduced (value a s (.work 1))

def addResult (origin current : Cpu) :=
  add (value origin current (.work 2)) (value origin current (.work 1))

private theorem add_result (a b : BlsFp2Add.Coefficients)
    (left : reduced a.values) (right : reduced b.values) :
    BlsFp2AddStandard.ethlibReference a.bytes b.bytes = add a.values b.values := by
  simp only [BlsFp2AddStandard.ethlibReference, BlsFp2AddStandard.toFp2, BlsFp2Add.Coefficients.bytes,
    BlsFpNeg.ofLE_words]
  change fromFp2 (toFp2 a.values + toFp2 b.values) = _
  rw [fp2_add, encode_decode _ left, encode_decode _ right]

theorem AtChild.add_lhs (h : AtChild fast base .denom a s t) :
    t.regs.get .rdi = (Operand.work 2).addr (layout a) := by
  rw [h.first]
  simp (config := {decide := true}) [CallSite.first, source, Regs.get_set_ne,
    Operand.addr, Operand.region, Layout.workArea, regionSlice, layout]

theorem AtChild.add_rhs (h : AtChild fast base .denom a s t) :
    t.regs.get .rsi = (Operand.work 1).addr (layout a) := by
  rw [h.second]
  simp (config := {decide := true}) [CallSite.second, source, Regs.get_set_ne,
    Operand.addr, Operand.region, Layout.workArea, regionSlice, layout]

theorem AtChild.add_target (h : AtChild fast base .denom a s t) :
    t.regs.get .rdx = (Operand.work 3).addr (layout a) := by
  rw [h.third (by simp)]
  simp (config := {decide := true}) [CallSite.third, source, Regs.get_set_ne,
    Operand.addr, Operand.region, Layout.workArea, regionSlice, layout]

theorem Invoke.add_resources (h : Invoke fast base CallSite.denom ra a s ev t)
    (room : AddRoom fast (CallSite.denom.target fast base) ra (slots fast base CallSite.denom a))
    (g : Geometry a) (ready : AddReady base a s) :
    ∃ c : BlsFp2AddStandard.X86_64.Call fast (CallSite.denom.target fast base),
      c.authority = ra ∧ c.cpu = t := by
  apply room.enter h.child.args (h.child.third_slot (by simp)) h.child.step.live h.kept h.link _ _
  · change (readFp2 (byteView t.mem) (t.regs.get .rdi)).canonical
    rw [h.child.add_lhs, h.child.read g]
    exact ready.lhs
  · change (readFp2 (byteView t.mem) (t.regs.get .rsi)).canonical
    rw [h.child.add_rhs, h.child.read g]
    exact ready.rhs

theorem AtChild.add_public (h : AtChild fast base CallSite.denom a s u)
    (k : AtChild fast base CallSite.denom b t v) (same : SamePublic a b) :
    BlsFp2AddStandard.X86_64.SamePublic u v := by
  refine ⟨?_, ?_, ?_, ?_, h.step.link.trans k.step.link.symm⟩
  · rw [h.stack,k.stack,same.work]
  · simp only [BlsFp2AddStandard.X86_64.left, h.add_lhs,k.add_lhs,same.layout_eq]
  · simp only [BlsFp2AddStandard.X86_64.right, h.add_rhs,k.add_rhs,same.layout_eq]
  · simp only [BlsFp2AddStandard.X86_64.dst, h.add_target,k.add_target,same.layout_eq]

theorem add_done {e : List Event} (g : Geometry a) (r : AddReady base a s)
    (h : Invoke fast base CallSite.denom ra a s ev t)
    (call : AddCall fast (CallSite.denom.target fast base) ra t e u) :
    Path fast base ra s (ev ++ e) u ∧ Wrote base a s u CallSite.denom 3 (addResult a s) := by
  have part : Piece fast base (BlsFp2AddStandard.X86_64.family fast (CallSite.denom.target fast base)) := by
    exact .add
  refine ⟨(Path.wrapper h.path).append (.linked part call.path), r.toLocalState.write g h.child call.frame ?_ ?_⟩
  · have res := call.value
    rw [h.child.add_lhs, h.child.add_rhs, h.child.add_target, h.child.read g (.work 2), h.child.read g (.work 1)] at res
    rw [add_result _ _ r.lhs r.rhs] at res
    exact values_from_bytes (add_reduced _ _) res
  · intro p away other
    apply call.outside p
    rintro (spill | dst)
    · exact away (h.child.spill g 32 (by decide) spill)
    · apply other
      rw [Operand.area]
      change (Region.mk (t.regs.get .rdx) 96).Contains p at dst
      rw [h.child.add_target] at dst
      exact dst


theorem paired_add (ga : Gate fast base ra a) (gb : Gate fast base rb b) (same : SamePublic a b)
    (left : AddRoom fast (CallSite.denom.target fast base) ra (slots fast base CallSite.denom a)) (right : AddRoom fast (CallSite.denom.target fast base) rb (slots fast base CallSite.denom b))
    (ha : AddReady base a s) (hb : AddReady base b t) :
    ∃ events outA outB, events.length ≤ 4 + BlsFp2AddStandard.X86_64.stepCount ∧
      Path fast base ra s events outA ∧ Path fast base rb t events outB ∧
      Wrote base a s outA CallSite.denom 3 (addResult a s) ∧
      Wrote base b t outB CallSite.denom 3 (addResult b t) := by
  obtain ⟨front,u,v,len,h,k⟩ := paired_invoke ha.toLocalState hb.toLocalState ga gb same
  obtain ⟨c,rfl,rfl⟩ := h.add_resources left ga.geometry ha
  obtain ⟨d,rfl,rfl⟩ := k.add_resources right gb.geometry hb
  obtain ⟨trail,m,n,count,l,r⟩ := add_pair c d (h.child.add_public k.child same)
  obtain ⟨pa,sa⟩ := add_done ga.geometry ha h l
  obtain ⟨pb,sb⟩ := add_done gb.geometry hb k r
  refine ⟨_, _, _, ?_, pa, pb, sa, sb⟩
  rw [List.length_append, count]
  exact Nat.add_le_add_right len _

#print axioms AtChild.add_lhs
#print axioms AtChild.add_rhs
#print axioms AtChild.add_target
#print axioms Invoke.add_resources
#print axioms AtChild.add_public
#print axioms add_done
#print axioms paired_add

end Crypto.BlsSimpleSwu.X86_64
