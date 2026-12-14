import Proofs.KzgChallenge.ARMSerial
import Proofs.KzgChallenge.ARMObservation
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (decodedEvents read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem result_limbs {image : Image} {base : Word} {c : Invocation image base}
    {m n : Arm64.Memory} (cells : SameCellsOn (scope image base c.cpu).protected m n) :
    readLimbs m (resultRegion c.cpu).base = readLimbs n (resultRegion c.cpu).base := by
  have member : resultRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.exclusive_valid member
  have limb (off : Nat) (fits : off + 8 ≤ 32) :
      m.read64 ((resultRegion c.cpu).base + BitVec.ofNat 64 off) =
      n.read64 ((resultRegion c.cpu).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    apply cells
    apply Or.inr
    refine ⟨resultRegion c.cpu, member, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change off + j.val < 32; have := j.isLt; omega)
  have low := limb 0 (by decide)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)]

structure Trace {image : Image} {base : Word} (c : Invocation image base)
    (events : List InstructionObservation) : Prop where
  phases : ∃ copied hashed before head sha args digest,
    ∃ h : HashPath c copied hashed head sha,
      BeforeReturn h before args digest ∧
        events = (((head ++ sha) ++ args) ++ digest) ++ returnEvents before

theorem trace_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {xs ys : List InstructionObservation}
    (left : Trace a xs) (right : Trace b ys) : xs = ys := by
  obtain ⟨_, _, _, _, _, _, _, hA, dA, x⟩ := left.phases
  obtain ⟨_, _, _, _, _, _, _, hB, dB, y⟩ := right.phases
  rw [x, y, prepare_public same hA hB, hash_public same hA hB]
  obtain ⟨args, body⟩ := digest_public same dA dB
  rw [args, body, return_public same dA dB]

end Crypto.Kzg.Challenge.ARM64
