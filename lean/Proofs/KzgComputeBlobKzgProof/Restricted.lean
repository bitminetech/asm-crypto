import Proofs.KzgComputeBlobKzgProof.Storage
import Proofs.KzgProofImpl.Original
set_option autoImplicit false
namespace Crypto.Kzg.ComputeBlobKzgProof

open Crypto.Baseline (BorrowScope Address)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.BatchInverse (words residue)
open Crypto.BlsG1Double (readPoint)
open EthLib.Cryptography.Kzg (TrustedSetup)
variable (sc : BorrowScope) {r : ProofImpl.Request} {m : Arm64.Memory} {st : TrustedSetup}

theorem clipped_words (a : Crypto.Baseline.Region) (m : Arm64.Memory) (i k : Nat) :
    words a (restrictMem sc m) i k = words a m i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [words,words,ih]
    simp only [residue,readLimbs,restricted_read64]

theorem clipped_inputs (h : r.eval.Canonical m) : r.eval.Canonical (restrictMem sc m) := by
  constructor
  · simpa only [residue,readLimbs,restricted_read64] using h.z
  · simpa only [Evaluate.Request.inputs,clipped_words] using h.poly

theorem clipped_setup (h : r.Setup st m) : r.Setup st (restrictMem sc m) := by
  have point (p : Address) : readPoint (restrictMem sc m) p = readPoint m p := by
    simp only [readPoint,Crypto.BlsFpNeg.ARM64.readWords,restricted_read64]
  constructor
  · intro i hi
    rw [point]
    exact h.data i hi
  · intro i hi
    rw [G1Fft.cells,point]
    exact h.curve i hi
  · simpa only [G1Lincomb.Request.src,G1Fft.cells,point] using h.value

theorem clipped_poly (r : ProofImpl.Request) (m : Arm64.Memory) :
    r.eval.polynomial (restrictMem sc m) = r.eval.polynomial m := by
  simp only [Evaluate.Request.polynomial,Evaluate.Request.inputs,clipped_words]

theorem clipped_point (r : ProofImpl.Request) (m : Arm64.Memory) :
    r.eval.atZ (restrictMem sc m) = r.eval.atZ m := by
  simp only [Evaluate.Request.atZ,residue,readLimbs,restricted_read64]

end Crypto.Kzg.ComputeBlobKzgProof
