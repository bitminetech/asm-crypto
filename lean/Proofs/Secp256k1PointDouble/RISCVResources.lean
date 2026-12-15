import Proofs.Secp256k1PointDouble.RISCVSchedule
import Proofs.Ed25519ScalarMul.RISCV64Grants
import Proofs.P256PointLoad.RISCVCoordinateGrants
import Proofs.Secp256k1ModSub.RISCVAccess
import Proofs.Ed25519ScalarAdd.RISCVAccess

namespace Crypto.Secp256k1.PointDouble.RISCV64

open Crypto.Ed25519.ScalarMul.RISCV64 (reordered reorder_effect reorder_memory nativeGrants)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded aligned_add)
open Crypto.P256.PointLoad.RISCV64 (lift_grants
  fieldRead)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.ModMul.RISCV64 (stackRegion savedStack constantRegion leftRegion rightRegion resultRegion)

set_option maxRecDepth 20000
set_option maxHeartbeats 9500000

def modulusRegion (s : CPU) : Region := ⟨s.reg 27, 40⟩
def scratch (s : CPU) : Region := ⟨s.reg 2 - 32#64, 32⟩

structure Resources (base : Addr) (s : CPU) : Prop where
  geometry : SlotGeometry s
  slotRead : ∀ (slot : Slot) off, off % 8 = 0 → off + 8 ≤ 32 →
    (Access.read (argumentAddress s slot + BitVec.ofNat 64 off) .double).permitted s.mem = true
  slotWrite : ∀ (slot : Slot) off, slot.val ≠ 9 → off % 8 = 0 → off + 8 ≤ 32 →
    (Access.write (argumentAddress s slot + BitVec.ofNat 64 off) .double).permitted s.mem = true
  tableRead : ∀ off, off % 8 = 0 → off + 8 ≤ 40 →
    (Access.read (s.reg 27 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  saveRead : ∀ off, off % 8 = 0 → off + 8 ≤ 32 →
    (Access.read ((scratch s).base + BitVec.ofNat 64 off) .double).permitted s.mem = true
  saveWrite : ∀ off, off % 8 = 0 → off + 8 ≤ 32 →
    (Access.write ((scratch s).base + BitVec.ofNat 64 off) .double).permitted s.mem = true
  scratchValid : (scratch s).Valid
  scratchSlots : ∀ slot : Slot, (scratch s).Disjoint (slotRegion s slot)
  scratchModulus : (scratch s).Disjoint (modulusRegion s)
  modulusValid : (modulusRegion s).Valid
  modulusSeparate : ∀ slot : Slot, slot.val ≠ 9 → (slotRegion s slot).Disjoint (modulusRegion s)
  modulus : (readLimbs s.mem (s.reg 27)).value = prime
  inverseWord : (s.mem.read64 (s.reg 27 + 32#64)).toNat = 0xd838091dd2253531
  parent : loaded image base s
  parentExec : CodeGrants image base s
  child : ∀ k : FieldOp, loaded (fieldImage k) (base + BitVec.ofInt 64 (target k)) s
  childExec : ∀ k : FieldOp, CodeGrants (fieldImage k) (base + BitVec.ofInt 64 (target k)) s

theorem destination_local (i : CallIndex) : (operation i).dst.val ≠ 9 := by
  have all : ∀ j : CallIndex, (operation j).dst.val ≠ 9 := by decide +kernel
  exact all i

private theorem stack_view {base : Addr} {i : CallIndex} {s : CPU}
    (entry : Entered base i s (entered i s)) : stackRegion (entered i s) = scratch s := by
  change Region.mk ((entered i s).reg 2 - 32#64) 32 = Region.mk (s.reg 2 - 32#64) 32
  rw [entry.stack]

theorem child_stack {base : Addr} {i : CallIndex} {s : CPU}
    (entry : Entered base i s (entered i s)) (work : Resources base s) : ChildStack i s where
  valid := (stack_view entry).symm ▸ work.scratchValid
  separate := fun j => (stack_view entry).symm ▸ work.scratchSlots j

theorem derive_grants {base : Addr} {i : CallIndex} {s : CPU}
    (entry : Entered base i s (entered i s)) (work : Resources base s) :
    let a := entered i s
    Crypto.AES128CTR.RISCV64.DataGrants (fieldCode (operation i).kind) a := by
  let a := entered i s
  have lhs off (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.read (a.reg 10 + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [entry.lhs, entry.memory]
    exact work.slotRead _ _ align fits
  have rhs off (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.read (a.reg 11 + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [entry.rhs, entry.memory]
    exact work.slotRead _ _ align fits
  have write off (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.write (a.reg 13 + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [entry.output, entry.memory]
    exact work.slotWrite _ _ (destination_local i) align fits
  have table off (align : off % 8 = 0) (fits : off + 8 ≤ 40) :
      (Access.read (a.reg 12 + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [entry.modulus, entry.memory]
    exact work.tableRead _ align fits
  have saveAddress : savedStack a = (scratch s).base := congrArg Region.base (stack_view entry)
  have saveRead off (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.read (savedStack a + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [saveAddress, entry.memory]
    exact work.saveRead _ align fits
  have saveWrite off (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.write (savedStack a + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [saveAddress, entry.memory]
    exact work.saveWrite _ align fits
  let leaf : Crypto.Ed25519.ScalarAdd.RISCV64.CallGrants a :=
    ⟨lhs, rhs, fun off align fits => table off align (by omega), write⟩
  cases (operation i).kind with
  | mul =>
    apply lift_grants
    apply nativeGrants
    constructor <;> simp only [savedStack, reorder_memory, reorder_effect] <;>
      first | exact lhs | exact rhs | exact table | exact write | exact saveRead | exact saveWrite
  | add => exact Crypto.Ed25519.ScalarAdd.RISCV64.call_grants leaf
  | sub => exact Crypto.Secp256k1.ModSub.RISCV64.call_grants leaf

theorem derive_inputs {base : Addr} {i : CallIndex} {s : CPU}
    (entry : Entered base i s (entered i s)) (work : Resources base s)
    (left : values s (operation i).left < prime) (right : values s (operation i).right < prime) :
    Operands (operation i).kind (entered i s) := by
  let a := entered i s
  have leftValue : (fieldRead a 10).value < (fieldRead a 12).value := by
    unfold fieldRead
    rw [entry.memory, entry.lhs, entry.modulus, work.modulus]
    exact left
  have rightValue : (fieldRead a 11).value < (fieldRead a 12).value := by
    unfold fieldRead
    rw [entry.memory, entry.rhs, entry.modulus, work.modulus]
    exact right
  have aligned : (a.reg 1).toNat % 2 = 0 := by
    rw [entry.link]
    rw [BitVec.toNat_add]
    have baseEven := work.parentExec.align
    have all : ∀ j : CallIndex, (BitVec.ofNat 64 (callOffset j + 4)).toNat % 2 = 0 := by decide +kernel
    have relativeEven := all i
    omega
  refine ⟨leftValue, rightValue, aligned, ?_⟩
  intro _
  have frame : stackRegion (reordered a) = scratch s := by
    simpa (config := {decide := true}) [stackRegion, savedStack, reorder_effect] using stack_view entry
  have outRegion : resultRegion (reordered a) = slotRegion s (operation i).dst := by
    unfold resultRegion; simp (config := {decide := true}) only [reorder_effect]
    exact congrArg (fun p => Region.mk p 32) entry.output
  have leftArea : leftRegion (reordered a) = slotRegion s (operation i).left := by
    unfold leftRegion; simp (config := {decide := true}) only [reorder_effect]
    exact congrArg (fun p => Region.mk p 32) entry.lhs
  have rightArea : rightRegion (reordered a) = slotRegion s (operation i).right := by
    unfold rightRegion; simp (config := {decide := true}) only [reorder_effect]
    exact congrArg (fun p => Region.mk p 32) entry.rhs
  have modArea : constantRegion (reordered a) = modulusRegion s := by
    unfold constantRegion; simp (config := {decide := true}) only [reorder_effect]
    exact congrArg (fun p => Region.mk p 40) entry.modulus
  refine ⟨⟨frame.symm ▸ work.scratchValid, outRegion.symm ▸ work.geometry.valid _,
    leftArea.symm ▸ work.geometry.valid _, rightArea.symm ▸ work.geometry.valid _, modArea.symm ▸ work.modulusValid,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [frame, outRegion]; exact work.scratchSlots _
  · rw [frame, leftArea]; exact work.scratchSlots _
  · rw [frame, rightArea]; exact work.scratchSlots _
  · rw [frame, modArea]; exact work.scratchModulus
  · unfold fieldRead
    rw [entry.memory, entry.modulus, work.modulus, work.inverseWord]
    constructor <;> decide +kernel

end Crypto.Secp256k1.PointDouble.RISCV64
