import Proofs.Secp256k1PointDouble.ARMFieldCalls
import Proofs.Secp256k1PointDouble.Schedule
import Proofs.P256PointLoad.WordMemory

namespace Crypto.Secp256k1.PointDouble.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad (kept_limbs read_written_limbs)

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

def slotRegion (s : State) (slot : Slot) : Region := ⟨argumentAddress s slot, 32⟩

def values (s : State) (slot : Slot) : Nat := (readLimbs s.mem (argumentAddress s slot)).value

structure SlotGeometry (s : State) : Prop where
  valid : ∀ i : Slot, (slotRegion s i).Valid
  disjoint : ∀ i j : Slot, i ≠ j → (slotRegion s i).Disjoint (slotRegion s j)

theorem field_step {base : BitVec 64} {i : CallIndex} {s t : State} {words : Words}
    (geometry : SlotGeometry s) (modulus : (readLimbs s.mem (s.readReg64 .x28)).value = prime)
    (result : Returned base i s t words) :
    values t = step evalResidue (values s) (operation i) := by
  have address (slot : Slot) : argumentAddress t slot = argumentAddress s slot := by
    simp only [argumentAddress, result.coefficientAddress, result.stack]
  have numeric : words.value = evalResidue (operation i).kind
      (values s (operation i).left) (values s (operation i).right) := by
    rw [result.value, modulus]
    cases (operation i).kind <;> rfl
  funext slot
  unfold values
  rw [address slot, result.memory]
  unfold step
  by_cases hit : slot = (operation i).dst
  · subst slot
    rw [Function.update_self, read_written_limbs]
    exact numeric
  · rw [Function.update_of_ne hit]
    have keep := kept_limbs s.mem (slotRegion s (operation i).dst) (slotRegion s slot) words rfl
      (geometry.valid _) (geometry.valid _) (geometry.disjoint _ _ (fun other => hit other.symm)) 0
      (by change 0 + 32 ≤ 32; decide)
    simpa only [slotRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using congrArg Words.value keep

end Crypto.Secp256k1.PointDouble.ARM64
