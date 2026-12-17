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
  {a : G1Lincomb.Request} {code : BitVec 64}

def linearScope (r : Request) (f : Stack) (e : Nat) : BorrowScope where
  shared p := ¬(f.callee.Contains p ∨ (r.combination e).writable p)
  exclusive p := f.callee.Contains p ∨ (r.combination e).writable p

theorem linear_held (r : Request) (f : Stack) (e : Nat) (p : Address) : (linearScope r f e).protected p :=
  (Classical.em _).symm

theorem restrict_linear (h : a.Inputs n) (b : BorrowScope) : a.Inputs (restrictMem b n) := by
  constructor
  · rw [restricted_read64];exact h.count
  · rw [restricted_read64];exact h.size
  · simpa only [G1Fft.Canonical,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
      restricted_read64] using h.data
  · simpa only [G1Fft.Curve,G1Fft.cells,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
      restricted_read64] using h.curve
  · simpa only [Fft.Canonical,Fft.cells,residue,readLimbs,restricted_read64] using h.scalars

theorem linear_scalars (b : BorrowScope) (a : G1Lincomb.Request) (m : Arm64.Memory) :
    a.xs (restrictMem b m) = a.xs m := by
  simp only [G1Lincomb.Request.xs,Fft.values,Fft.cells,residue,readLimbs,restricted_read64]

theorem linear_points (b : BorrowScope) (a : G1Lincomb.Request) (m : Arm64.Memory) :
    a.src (restrictMem b m) = a.src m := by
  simp only [G1Lincomb.Request.src,G1Fft.cells,Crypto.BlsG1Double.readPoint,
    Crypto.BlsFpNeg.ARM64.readWords,restricted_read64]

theorem linear_result (b : BorrowScope)
    (h : a.Result (restrictMem b n) (restrictMem b t) code) : a.Result n t code := by
  unfold G1Lincomb.Request.Result at h ⊢
  rw [linear_scalars,linear_points] at h
  refine ⟨h.1,?_,h.2.2⟩
  intro ok
  obtain ⟨v,hv,p⟩ := h.2.1 ok
  refine ⟨v,hv,p.move ?_⟩
  simp only [Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,restricted_read64]

theorem linear_public (h : Fixed r m n) (g : Fixed r k t) (v : r.Valid)
    (same : r.coefficients m = r.coefficients k) (e : Nat) :
    (r.combination e).xs n = (r.combination e).xs t := by
  apply Vector.toArray_inj.mp
  rw [Request.combination_scalars,Request.combination_scalars,h.coefficients v,g.coefficients v,same]

theorem Building.headers (h : Building r st m n e) (l : Layout r f) (he : e < 63)
    (input : r.Inputs st m) (store : BatchInverse.Outside f.callee (mark r e n) k) :
    (r.combination e).Inputs k ∧ Building r st m k e ∧ Preserved r f n k :=
  ⟨Fk20.marked l (h.fixed.inputs l.valid input) he store,h.marked l he store,
    (l.marked e store).keep l (fun p hp => .inl (l.headers e p hp))⟩

theorem Building.advance (h : Building r st m k e) (l : Layout r f) (he : e < 63)
    (input : r.Inputs st m) (stable : ReturnFrame r f k t (r.combination e).writable)
    (res : (r.combination e).Result k t code) :
    code = 0 ∧ Building r st m t (e+1) ∧ Preserved r f k t :=
  ⟨res.2.2.1 (Nat.le_refl _),h.linear l he input (stable.keeps l) res,
    stable.keep l (fun _ hp => .inl (l.linear_write he hp))⟩

#print axioms Building.advance
#print axioms linear_result
end Crypto.Kzg.Fk20
