import Proofs.KzgVerifyCellKzgProofBatch.Distinct
import Proofs.KzgVerifyCellKzgProofBatch.Capacity
import Proofs.KzgBatchImages.Workspace
import Proofs.KzgCellChallenge.Capacity
import Proofs.KzgCellChallenge.EthLib

set_option autoImplicit false
namespace Crypto.Kzg.VerifyCellKzgProofBatch
open EthLib.Cryptography.Kzg (KZGCommitment Bytes48)
open EthLib.Base (distinctPlaces)
open BatchImages.Workspace
open CellChallenge (scratchWord scratchBytes scratch_size scratch_exact Entry)
open Crypto.Baseline (Region)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.FrSub (modulus)

/-- Check the overflow boundary even for a count that fits a commitment list.
A shift of this count to a byte requirement would discard its high bit. -/
theorem overflow_case :
    let n := 2251799813685248#64
    CountFits n ∧ (n <<< 13) = 0 ∧ ∀ cap : BitVec 64,
      (cap >>> 13).toNat < (n + 256#64).toNat := by
  dsimp only
  refine ⟨by unfold CountFits; decide, by decide, ?_⟩
  intro cap
  rw [capacity_test _ _ (by unfold CountFits; decide)]
  exact Nat.lt_of_lt_of_le cap.isLt (by decide)

def retained (xs : List KZGCommitment) := (distinctPlaces xs).1.map KZGCommitment.bytes

theorem retained_le (xs : List KZGCommitment) : (retained xs).size ≤ xs.length := by
  rw [retained, Array.size_map]
  exact (distinct_sizes xs).1

variable {r : Region} {capacity : Nat} (xs : List KZGCommitment)
  (ready : Ready r capacity xs.length) (mapped : r.bytes ≤ 2^62)

include ready mapped

theorem transcript_limit : 48 + 48 * (retained xs).size + 2112 * xs.length < 2^61 := by
  have space := ready.space
  have count := retained_le xs
  omega

theorem cell_scratch :
    let m := (retained xs).size
    let n := xs.length
    let size := scratchWord (BitVec.ofNat 64 m) (BitVec.ofNat 64 n)
    size.toNat = scratchBytes m n ∧ Usable r (cellData n) size.toNat ∧
      (slot r (cellData n) size.toNat).Disjoint (slot r (cellMsm n) (msm m)) := by
  dsimp only
  rw [scratch_exact _ _ (transcript_limit xs ready mapped), scratch_size]
  have slots := cell_extents ready (retained_le xs) (.inl rfl)
  exact ⟨rfl, slots.1, slots.2.2⟩

theorem digest_call_result (es : Array Entry) (length : es.size = xs.length) :
    let cs := retained xs
    let sha := Crypto.Reference.sha256 (CellChallenge.message cs es)
    FrFromDigest.referenceBytes sha.2 =
      toLE 32 ((CellChallenge.ethLibChallenge cs es).val * 2 ^ 256 % modulus) := by
  dsimp only
  rw [← CellChallenge.ethLib_bytes]
  apply CellChallenge.digest_call_result
  change (CellChallenge.message (retained xs) es).bytes.size < 2 ^ 61
  rw [CellChallenge.message_size, length]
  exact transcript_limit xs ready mapped

#print axioms overflow_case
#print axioms cell_scratch
#print axioms digest_call_result

end Crypto.Kzg.VerifyCellKzgProofBatch
