import Proofs.BlsSimpleSwu.RISCVSelect

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp2Sgn0.RISCV64 (inputRegion outputRegion stackRegion)

def signSite (y : Bool) : CallSite := if y then .signY else .signU
def signSource (y : Bool) : Operand := if y then .work 6 else .input
def signOffset (y : Bool) : Nat := if y then 872 else 864
def signArea (origin : CPU) (y : Bool) : Region := scratch origin (signOffset y) 8

structure SignReady (base : Addr) (origin current : CPU) (y : Bool) : Prop extends
    LocalState base origin current (signSite y).start where
  canonical : reduced (read (layout origin) current.mem (signSource y))

structure SignGeometry (base : Addr) (origin e : CPU) (y : Bool) : Prop where
  src : inputRegion e = (signSource y).region (layout origin)
  dst : outputRegion e = signArea origin y
  child : stackRegion e = childArea origin 400

variable {base : Addr} {origin s : CPU} {y : Bool}

theorem sign_geometry (p : SignReady base origin s y) :
    SignGeometry base origin (entered (signSite y) base s) y := by
  let e := entered (signSite y) base s
  have call := entered_effect (signSite y) base s
  constructor
  · change Region.mk (e.reg 10#5) 96 = _
    rw [show e.reg 10#5 = _ from call.first]
    cases y
    · exact congrArg (fun p => Region.mk p 96) p.cursor.inputPointer
    · exact congrArg (fun p => Region.mk (p + 576#64) 96) p.cursor.stack
  · change Region.mk (e.reg 11#5) 8 = Region.mk (scratch origin (signOffset y) 8).base 8
    rw [show e.reg 11#5 = _ from call.second,scratch_base]
    cases y <;> simp [signSite,CallSite.second,p.cursor.stack,signOffset]
  · change Region.mk (e.reg 2#5 - 400#64) 400 = _
    rw [show e.reg 2#5 = _ from call.stack,p.cursor.stack,← child_base origin 400 (by decide)]
    rfl

theorem sign_bound (y : Bool) : 1552 + signOffset y + 8 ≤ 2432 := by cases y <;> decide

theorem sign_valid (c : Invocation base) (y : Bool) : (signArea c.cpu y).Valid :=
  local_valid c.toResources _ _ ((sign_bound y).trans (by decide))

theorem sign_slot (origin : CPU) (i : Fin 9) :
    (Operand.work i).region (layout origin) = scratch origin (96 * i.val) 96 := by
  change Region.mk (workingStack origin + BitVec.ofNat 64 (96 * i.val)) 96 =
    Region.mk (scratch origin (96 * i.val) 96).base 96
  rw [scratch_base]

theorem slot_bit_disjoint (c : Invocation base) (i : Fin 9) (y : Bool) :
    ((Operand.work i).region (layout c.cpu)).Disjoint (signArea c.cpu y) := by
  rw [sign_slot]
  exact local_disjoint c.toResources _ _ _ _ (by cases y <;> unfold signOffset <;> simp <;> omega)
    ((sign_bound y).trans (by decide))

theorem sign_inside (c : Invocation base) (y : Bool) {q : Addr} (m : (signArea c.cpu y).Contains q) :
    (frame c.cpu).Contains q :=
  local_inside c.toResources _ _ ((sign_bound y).trans (by decide)) m

theorem sign_aligned (c : Invocation base) (y : Bool) : (signArea c.cpu y).base.toNat % 8 = 0 := by
  rw [signArea,scratch_base]
  exact stack_address_aligned c _ (by cases y <;> decide)

theorem sign_stack (c : Invocation base) (y : Bool) :
    (childArea c.cpu 400).Disjoint (signArea c.cpu y) :=
  local_disjoint c.toResources (1552-400) 400 (1552+signOffset y) 8
    (by omega) ((sign_bound y).trans (by decide))

theorem sign_coefficients (s : CPU) :
    (BlsFp2Sgn0.RISCV64.coefficient s false).base = (inputRegion s).base ∧
    (BlsFp2Sgn0.RISCV64.coefficient s true).base = (inputRegion s).base + 48#64 := by
  simp [BlsFp2Sgn0.RISCV64.coefficient, Crypto.HMACSHA256.regionSlice]

#print axioms sign_geometry
#print axioms sign_bound
#print axioms sign_valid
#print axioms sign_slot
#print axioms slot_bit_disjoint
#print axioms sign_inside
#print axioms sign_aligned
#print axioms sign_stack
#print axioms sign_coefficients

end Crypto.BlsSimpleSwu.RISCV64
