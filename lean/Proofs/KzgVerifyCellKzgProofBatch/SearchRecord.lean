import Proofs.KzgVerifyCellKzgProofBatch.SearchTable
import Proofs.BlsFpNeg.ARM64Serial
import Proofs.KzgVerifyCellKzgProofBatch.Lookup

set_option autoImplicit false
namespace Crypto.Kzg.VerifyCellKzgProofBatch.SearchSlots

open Crypto.Baseline (Address)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Kzg (KZGCommitment)

/-- All six input words remain outside the wrapper's local slots. -/
structure Encoded (sp : Address) (m : Arm64.Memory) (p : Address) (key : KZGCommitment) : Prop where
  separate : ∀ i < 6, Separate sp (p + BitVec.ofNat 64 (8 * i))
  bytes : (readWords m p).bytes = key.bytes

theorem Encoded.step {sp p : Address} {m : Arm64.Memory} {key : KZGCommitment}
    (h : Encoded sp m p key) (j : Nat) : Encoded sp (SearchSlots.step m sp j) p key := by
  refine ⟨h.separate,?_⟩
  have word (i : Nat) (lt : i < 6) := (h.separate i lt).table m j
  have a : (SearchSlots.step m sp j).read64 p = m.read64 p := by simpa using word 0 (by decide)
  have b : (SearchSlots.step m sp j).read64 (p+8) = m.read64 (p+8) := word 1 (by decide)
  have c : (SearchSlots.step m sp j).read64 (p+16) = m.read64 (p+16) := word 2 (by decide)
  have d : (SearchSlots.step m sp j).read64 (p+24) = m.read64 (p+24) := word 3 (by decide)
  have e : (SearchSlots.step m sp j).read64 (p+32) = m.read64 (p+32) := word 4 (by decide)
  have f : (SearchSlots.step m sp j).read64 (p+40) = m.read64 (p+40) := word 5 (by decide)
  rw [← h.bytes,readWords,readWords,a,b,c,d,e,f]

#print axioms Encoded.step
end Crypto.Kzg.VerifyCellKzgProofBatch.SearchSlots
