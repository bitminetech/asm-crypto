import Proofs.BlsSimpleSwu.ARMSign
import Proofs.BlsSimpleSwu.ARMSelect

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Sgn0.ARM64 (stepBound)

variable {base : Address} {s t : State} {x y : Value}

theorem signU_ready (c : Invocation base) (h : Selected base c.cpu s x y) : SignReady base c.cpu s false := by
  refine ⟨h.toLocalState,?_⟩
  change BlsFp6Mul.reduced (read (layout base c.cpu) s.mem .input)
  rw [parameter_read c h.context]; exact c.canonical

structure SignedU (base : Address) (origin current : State) (x y : Value) : Prop extends
    SignReady base origin current true where
  xValue : read (layout base origin) current.mem (.work 5) = x
  yValue : read (layout base origin) current.mem (.work 6) = y
  value : plan (parameter origin) = picked (parameter origin) x y
  signU : current.mem.read64 (signArea origin false).base = sign (parameter origin)

theorem after_signU (c : Invocation base) (h : Selected base c.cpu s x y)
    (w : Signed base c.cpu s t false) : SignedU base c.cpu t x y := by
  have val := (w.work c 6).trans h.yValue
  refine ⟨⟨w.toLocalState,?_⟩,(w.work c 5).trans h.xValue,val,h.value,?_⟩
  · change BlsFp6Mul.reduced (read (layout base c.cpu) t.mem (.work 6))
    rw [val]; exact h.valid
  · rw [w.bit,signResult]
    change sign (read (layout base c.cpu) s.mem .input) = _
    rw [parameter_read c h.context]

structure SignedPoint (base : Address) (origin current : State) (x y : Value) : Prop extends
    LocalState base origin current 480 where
  xValue : read (layout base origin) current.mem (.work 5) = x
  yValue : read (layout base origin) current.mem (.work 6) = y
  valid : BlsFp6Mul.reduced y
  value : plan (parameter origin) = picked (parameter origin) x y
  signU : current.mem.read64 (signArea origin false).base = sign (parameter origin)
  signY : current.mem.read64 (signArea origin true).base = sign y

theorem after_signY (c : Invocation base) (h : SignedU base c.cpu s x y)
    (w : Signed base c.cpu s t true) : SignedPoint base c.cpu t x y := by
  refine ⟨w.toLocalState,(w.work c 5).trans h.xValue,(w.work c 6).trans h.yValue,?_,h.value,?_,?_⟩
  · rw [← h.yValue]; exact h.canonical
  · refine Eq.trans ?_ h.signU
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _
      (sign_valid c false) i.val i.isLt
    apply w.keep
    · exact fun v => local_disjoint c 1136 320 2320 8 (by decide) (by decide) _ ⟨v,hit⟩
    · exact fun v => local_disjoint c 2320 8 2328 8 (by decide) (by decide) _ ⟨hit,v⟩
  · rw [w.bit,signResult]
    change sign (read (layout base c.cpu) s.mem (.work 6)) = _
    rw [h.yValue]

def signsBound := (3 + stepBound) + (3 + stepBound)

theorem through_sign (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Selected base a.cpu s x y) (hb : Selected base b.cpu t x y) :
    ∃ sa sb ev, ev.length ≤ signsBound ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      SignedPoint base a.cpu sa x y ∧ SignedPoint base b.cpu sb x y := by
  obtain ⟨_,_,_,n,pa,pb,ua,ub⟩ := paired_sign a b same (signU_ready a ha) (signU_ready b hb)
  have ya := after_signU a ha ua
  have yb := after_signU b hb ub
  obtain ⟨_,_,_,m,qa,qb,wa,wb⟩ := paired_sign a b same ya.toSignReady yb.toSignReady
  refine ⟨_,_,_,?_,pa.append qa,pb.append qb,after_signY a ya wa,after_signY b yb wb⟩
  rw [List.length_append]
  exact Nat.add_le_add n m

#print axioms signU_ready
#print axioms after_signU
#print axioms after_signY
#print axioms through_sign

end Crypto.BlsSimpleSwu.ARM64
