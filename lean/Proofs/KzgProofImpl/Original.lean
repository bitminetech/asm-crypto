import Proofs.KzgProofImpl.LinearData
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace Crypto.Kzg.ProofImpl
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Scratch slot residue words words_same)
open Crypto.Kzg.QuotientInDomain (Holds)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {r : Request} {f g : Stack} {m n k u : Arm64.Memory} {p : Address} {i : Nat}


open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st : TrustedSetup}

theorem Request.Result.original (b : BorrowScope) (a : r.Result st (restrictMem b m) n) :
    r.Result st m n := by
  have words_eq (i k : Nat) : words r.eval.input (restrictMem b m) i k = words r.eval.input m i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [words,words,ih]
      simp only [residue,readLimbs,restricted_read64]
  have poly : r.eval.polynomial (restrictMem b m) = r.eval.polynomial m := by
    simp only [Evaluate.Request.polynomial,Evaluate.Request.inputs,words_eq]
  have point : r.eval.atZ (restrictMem b m) = r.eval.atZ m := by
    simp only [Evaluate.Request.atZ,residue,readLimbs,restricted_read64]
  obtain ⟨p,x,y,z⟩ := a.output
  refine ⟨?_,p,x,?_,?_⟩
  · simpa only [Evaluate.Request.answer,poly,point] using a.value
  · simpa only [Request.scalars,Evaluate.Request.answer,poly,point] using y
  · simpa only [Evaluate.Request.answer,poly,point] using z

end Crypto.Kzg.ProofImpl
