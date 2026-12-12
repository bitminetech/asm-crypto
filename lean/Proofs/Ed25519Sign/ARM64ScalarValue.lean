import Proofs.Ed25519Sign.ARM64ScalarStage
import Proofs.Ed25519Sign.ReferenceBridge
import Proofs.Ed25519ScalarReduce.ARMScheduled

namespace Crypto.Ed25519.Sign.ARM64.Scalar

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt blockAt_words blockAt_same_cells words_decode)
open EthLib.Base.ByteOrder (ofLE toLE)

attribute [local irreducible] blockAt readLimbs

theorem block_value (m : Arm64.Memory) (p : Word) :
    ofLE (blockAt m p) = (readLimbs m p).value := by
  rw [blockAt_words, words_decode]

theorem block_bound {m : Arm64.Memory} {p : Word} {bytes : Vector UInt8 32}
    (equal : blockAt m p = bytes) (range : ofLE bytes < Crypto.Ed25519.ScalarAdd.order) :
    (readLimbs m p).value < Crypto.Ed25519.ScalarAdd.order := by
  rwa [← block_value, equal]

theorem pool_bytes {base root m} (images : Reduce.Images base root m) :
    blockAt m (base + 5912#64) = Crypto.Ed25519.ScalarAdd.orderBytes ∧
    blockAt m (base + 5912#64 + 72#64) = montgomeryR2 := by
  have h := pool_values images
  refine ⟨?_, ?_⟩
  · rw [blockAt_words, h.1]
    rfl
  · rw [blockAt_words, h.2.2]
    rfl

private theorem preservedBlock {scope : BorrowScope} {m n : Arm64.Memory} (p : Word)
    (valid : (⟨p, 32⟩ : Region).Valid)
    (owned : ∀ x, (⟨p, 32⟩ : Region).Contains x → scope.protected x)
    (cells : SameCellsOn scope.protected m n) : blockAt n p = blockAt m p := by
  apply blockAt_same_cells
  intro i
  exact (cells _ (owned _ (caller_region_contains_offset _ valid _ i.isLt))).symm

set_option maxHeartbeats 1600000 in
theorem argumentBytes {slot base root signature scope} {s entry : State}
    (q : Input slot base root signature scope s)
    (entryView : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (held : SameCellsOn scope.protected s.mem entry.mem) :
    blockAt entry.mem (entry.readReg64 .x0) = blockAt s.mem (s.sp + BitVec.ofNat 64 slot.leftOffset) ∧
    blockAt entry.mem (entry.readReg64 .x1) = blockAt s.mem (slot.rightAddress base s.sp) ∧
    blockAt entry.mem (entry.readReg64 .x2) = Crypto.Ed25519.ScalarAdd.orderBytes := by
  have areas := regions slot base root signature s entry q.pc q.sp q.modulus q.output entryView
  have grants := geometry (slot := slot) q.stack q.images q.destination
  have args := setup slot base signature s entry q.pc q.modulus q.output entryView
  have left := preservedBlock (entry.readReg64 .x0) (Eq.mp (congrArg Region.Valid areas.1.symm) grants.left.valid)
    (fun p h => q.leftOwned p (areas.1 ▸ h)) held
  have right := preservedBlock (entry.readReg64 .x1) (Eq.mp (congrArg Region.Valid areas.2.1.symm) grants.right.valid)
    (fun p h => q.rightOwned p (areas.2.1 ▸ h)) held
  rw [args.2.2.2.1] at left
  rw [args.2.2.2.2.1] at right
  refine ⟨by rwa [args.2.2.2.1], by rwa [args.2.2.2.2.1], ?_⟩
  rw [args.2.2.2.2.2.1]
  exact (pool_bytes (q.images.transfer q.owned held)).1

namespace Product

open Crypto.Ed25519.ScalarMul.ARM64.Standard (Invocation Result resultOf encodeLimbs)

theorem value {kind : Product} {base root signature scope} {s out : State}
    (q : Input kind.slot base root signature scope s) {c : Invocation (mulBase base)}
    (result : Result c out)
    (entry : CPUProjection c.cpu = CPUProjection (childEntry kind.slot.stage s))
    (held : SameCellsOn scope.protected s.mem c.cpu.mem) :
    blockAt out.mem (kind.slot.resultAddress s.sp signature) =
      Crypto.Ed25519.ScalarMul.rfcMontgomery
        (blockAt s.mem (s.sp + BitVec.ofNat 64 kind.slot.leftOffset))
        (blockAt s.mem (kind.slot.rightAddress base s.sp)) := by
  have args := setup kind.slot base signature s c.cpu q.pc q.modulus q.output entry
  have bytes := argumentBytes q entry held
  rw [← args.2.2.2.2.2.2.1]
  have done := result.bytes
  unfold resultOf at done
  simp only [encodeLimbs, ← blockAt_words] at done
  rw [done, bytes.1, bytes.2.1, bytes.2.2, Crypto.Ed25519.ScalarMul.generic_at_order]

end Product

namespace Addition

open Crypto.Ed25519.ScalarAdd.ARM64.Standard (Invocation Result resultOf encodeLimbs)

theorem value {base root signature scope} {s out : State}
    (q : Input .add base root signature scope s) {c : Invocation 136 (addBase base)}
    (result : Result c out)
    (entry : CPUProjection c.cpu = CPUProjection (childEntry Slot.add.stage s))
    (held : SameCellsOn scope.protected s.mem c.cpu.mem) :
    blockAt out.mem (signature + 32#64) =
      Crypto.Ed25519.ScalarAdd.rfcAdd (blockAt s.mem (s.sp + 256#64)) (blockAt s.mem (s.sp + 128#64)) := by
  have args := setup .add base signature s c.cpu q.pc q.modulus q.output entry
  have bytes := argumentBytes q entry held
  have dst : c.cpu.readReg64 .x3 = signature + 32#64 := args.2.2.2.2.2.2.1
  rw [← dst]
  have done := result.bytes
  unfold resultOf at done
  have limbAgreement (m : Arm64.Memory) (p : Word) :
      Crypto.Ed25519.ScalarAdd.ARM64.readLimbs m p = readLimbs m p := by
    unfold Crypto.Ed25519.ScalarAdd.ARM64.readLimbs readLimbs
    rfl
  simp only [encodeLimbs, limbAgreement, ← blockAt_words] at done
  rw [done, bytes.1, bytes.2.1, bytes.2.2, Crypto.Ed25519.ScalarAdd.generic_at_order]
  rfl

end Addition

#print axioms Product.value
#print axioms Addition.value

end Crypto.Ed25519.Sign.ARM64.Scalar
