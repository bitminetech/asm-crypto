import Proofs.KzgBlobToKzgCommitment.Storage
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.BlobToKzgCommitment
open Crypto.Baseline (BorrowScope Address Region)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Kzg (Blob TrustedSetup)

def shield (parent : BorrowScope) (saved : Region) : BorrowScope where
  shared p := parent.shared p ∨ saved.Contains p
  exclusive p := parent.exclusive p ∧ ¬saved.Contains p

theorem shield_read {parent : BorrowScope} {saved : Region} {p : Address} (h : parent.protected p) :
    (shield parent saved).protected p := by
  rcases h with h | h
  · exact .inl (.inl h)
  by_cases owned : saved.Contains p
  · exact .inl (.inr owned)
  · exact .inr ⟨h,owned⟩

theorem shield_route {parent : BorrowScope} {saved : Region}
    (inside : ∀ p, saved.Contains p → parent.exclusive p) :
    Delegated parent (shield parent saved) :=
  ⟨fun p h => h.elim Or.inl (fun a => .inr (inside p a)),fun _ h => h.1⟩

variable {m : Arm64.Memory} {b : Buffers} {st : TrustedSetup} {blob : Blob}

theorem Setup.restrict (h : Setup b st m) (sc : BorrowScope) : Setup b st (restrictMem sc m) := by
  constructor
  · simpa only [G1Fft.Canonical,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
      restricted_read64] using h.encoded
  · simpa only [G1Fft.Curve,G1Fft.cells,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
      restricted_read64] using h.curve
  · simpa only [G1Lincomb.Request.src,G1Fft.cells,Crypto.BlsG1Double.readPoint,
      Crypto.BlsFpNeg.ARM64.readWords,restricted_read64] using h.value

theorem Parsed.restrict (h : Parsed b blob m) (sc : BorrowScope) : Parsed b blob (restrictMem sc m) := by
  constructor
  · simpa only [Fft.Canonical,Fft.cells,residue,readLimbs,restricted_read64] using h.canonical
  · simpa only [G1Lincomb.Request.xs,Fft.values,Fft.cells,residue,readLimbs,restricted_read64] using h.value

end Crypto.Kzg.BlobToKzgCommitment
