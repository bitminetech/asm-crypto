import Proofs.KzgFk20.Progress
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.Fk20

open Crypto.Baseline (BorrowScope Address Region)
open Crypto.Kzg.BatchInverse (Stack residue)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {r : Request} {f : Stack} {st : TrustedSetup} {e : Nat} {m n k t : Arm64.Memory}
  {a : G1Fft.Request}

def fftScope (r : Request) (f : Stack) : BorrowScope where
  shared p := ¬(f.callee.Contains p ∨ r.points.Contains p)
  exclusive p := f.callee.Contains p ∨ r.points.Contains p

theorem fft_held (r : Request) (f : Stack) (p : Address) : (fftScope r f).protected p :=
  (Classical.em _).symm

theorem restrict_fft (h : a.Inputs n) (b : BorrowScope) : a.Inputs (restrictMem b n) := by
  constructor
  · rw [restricted_read64];exact h.size
  · simpa only [G1Fft.Canonical,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
      restricted_read64] using h.data
  · simpa only [G1Fft.Curve,G1Fft.cells,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
      restricted_read64] using h.curve
  · simpa only [Fft.Canonical,Fft.cells,residue,readLimbs,restricted_read64] using h.roots

theorem fft_result (b : BorrowScope)
    (h : a.Result (restrictMem b n) (restrictMem b t)) : a.Result n t := by
  have state (m : Arm64.Memory) : G1Fft.cells a.state (restrictMem b m) = G1Fft.cells a.state m := by
    funext i
    simp only [G1Fft.cells,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,restricted_read64]
  have factors : G1Fft.factors a.roots (restrictMem b n) = G1Fft.factors a.roots n := by
    funext i
    simp only [G1Fft.factors,Fft.cells,residue,readLimbs,restricted_read64]
  unfold G1Fft.Request.Result at h ⊢
  rw [state,state,factors] at h
  exact ⟨by simpa only [G1Fft.Canonical,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
    restricted_read64] using h.1,h.2⟩

#print axioms fft_result
end Crypto.Kzg.Fk20
