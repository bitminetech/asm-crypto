import Proofs.P256PointDouble.RISCVFieldCalls
import Proofs.P256PointDouble.Schedule
import Proofs.P256PointLoad.WordMemory

namespace Crypto.P256.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad (kept_limbs read_written_limbs)
open Crypto.P256.PointLoad.RISCV64 (FieldEffect fieldCode fieldRun fieldRead fieldMemory)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

def slotRegion (s : CPU) (i : Slot) : Region := ⟨argumentAddress s i, 32⟩

def values (s : CPU) (i : Slot) : Nat := (readLimbs s.mem (argumentAddress s i)).value

structure SlotGeometry (s : CPU) : Prop where
  valid : ∀ i : Slot, (slotRegion s i).Valid
  disjoint : ∀ i j : Slot, i ≠ j → (slotRegion s i).Disjoint (slotRegion s j)

structure ChildStack (i : CallIndex) (s : CPU) : Prop where
  valid : (Crypto.P256.ModMul.RISCV64.stackRegion (entered i s)).Valid
  separate : ∀ slot : Slot, (Crypto.P256.ModMul.RISCV64.stackRegion (entered i s)).Disjoint (slotRegion s slot)

theorem keeps_coefficient (kind : FieldOp) (s : CPU) : (fieldRun kind s).reg 26 = s.reg 26 := by
  have static : ∀ k : FieldOp, (fieldCode k).all (fun op => !(op.registerTarget == some 26)) = true := by
    intro k
    cases k <;> decide +kernel
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro instruction present writes
  have tested := List.all_eq_true.mp (static kind) instruction present
  simp [writes] at tested

private theorem field_memory_keeps {base : Addr} {i : CallIndex} {s : CPU}
    (entry : Entered base i s (entered i s)) (geometry : SlotGeometry s)
    (stack : (operation i).kind = .mul → ChildStack i s) (j : Slot) :
    readLimbs (fieldMemory (operation i).kind (entered i s)) (argumentAddress s j) =
      readLimbs s.mem (argumentAddress s j) := by
  let a := entered i s
  cases operationKind : (operation i).kind
  case mul =>
    have child := stack operationKind
    have kept : readLimbs (Crypto.P256.ModMul.RISCV64.savedMemory a) (argumentAddress s j) =
        readLimbs a.mem (argumentAddress s j) :=
      Crypto.P256.ModMul.RISCV64.load_limbs_outside a child.valid (slotRegion s j)
        (geometry.valid j) (child.separate j) (by change 32 ≤ 32; decide)
    change readLimbs (Crypto.P256.ModMul.RISCV64.savedMemory a) (argumentAddress s j) = _
    exact kept.trans (congrArg (fun m => readLimbs m (argumentAddress s j)) entry.memory)
  case add => exact congrArg (fun m => readLimbs m (argumentAddress s j)) entry.memory
  case sub => exact congrArg (fun m => readLimbs m (argumentAddress s j)) entry.memory

theorem field_step {base : Addr} {i : CallIndex} {s : CPU} {words : Words}
    (entry : Entered base i s (entered i s)) (geometry : SlotGeometry s)
    (stack : (operation i).kind = .mul → ChildStack i s)
    (modulus : (readLimbs s.mem (s.reg 27)).value = prime)
    (effect : FieldEffect (operation i).kind (entered i s) (performed i s) words) :
    values (performed i s) = step evalResidue (values s) (operation i) := by
  let a := entered i s
  have coefficientAddress : (performed i s).reg 26 = s.reg 26 :=
    (keeps_coefficient _ a).trans entry.parentCoefficient
  have stackAddress : (performed i s).reg 2 = s.reg 2 := effect.stack.trans entry.stack
  have address (slot : Slot) : argumentAddress (performed i s) slot = argumentAddress s slot := by
    simp only [argumentAddress, coefficientAddress, stackAddress]
  have numeric : words.value = evalResidue (operation i).kind
      (values s (operation i).left) (values s (operation i).right) := by
    rw [effect.value]
    unfold fieldRead
    rw [entry.memory, entry.lhs, entry.rhs, entry.modulus, modulus]
    cases (operation i).kind <;> rfl
  have kept := field_memory_keeps entry geometry stack
  funext slot
  unfold values step
  rw [address slot, effect.memory, entry.output]
  by_cases hit : slot = (operation i).dst
  · subst slot
    rw [Function.update_self]
    exact (congrArg Words.value (read_written_limbs _ _ _)).trans numeric
  · rw [Function.update_of_ne hit]
    have stay := kept_limbs (fieldMemory (operation i).kind a) (slotRegion s (operation i).dst)
      (slotRegion s slot) words rfl (geometry.valid _) (geometry.valid _)
      (geometry.disjoint _ _ (fun h => hit h.symm)) 0 (by change 0 + 32 ≤ 32; decide)
    have atSlot : readLimbs (writeLimbs (fieldMemory (operation i).kind a) (argumentAddress s (operation i).dst) words)
        (argumentAddress s slot) = readLimbs (fieldMemory (operation i).kind a) (argumentAddress s slot) := by
      simpa only [slotRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using stay
    exact congrArg Words.value (atSlot.trans (kept slot))

end Crypto.P256.PointDouble.RISCV64
