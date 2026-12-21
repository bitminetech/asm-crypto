import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationKeep
import Proofs.BlsHashToG2Point.RISCVRecover

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.Baseline (Address BorrowScope Region)
open Crypto.RISCV64 (CPU Access)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_mem restricted_read64)
open Crypto.BlsHashToG2Point.RISCV64.Stages (exclusive_cell)
open Crypto.Kzg.BatchInverse (words residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {base : Address} {s t : CPU}

/-- Restrict grants to addresses preserved by the enclosing schedule. -/
def retained (keep : Address → Prop) : BorrowScope := ⟨fun _ => False,keep⟩

theorem viewWords (scope : BorrowScope) (r : Region) (m : Arm64.Memory) (i n : Nat) :
    words r (restrictMem scope m) i n = words r m i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [words,ih,residue,readLimbs,restricted_read64]

theorem Returned.restrict (ans : Returned base s t) {keep : Address → Prop}
    (inside : ∀ p, (scope base s).protected p → keep p) :
    Returned base s (view (retained keep) t) := by
  refine ⟨?_,ans.status,ans.link,ans.stack,ans.saved,ans.fixedRegisters,?_⟩
  · obtain ⟨spec,canonical,roots,factor⟩ := ans.value
    constructor
    · rw [view_mem,viewWords]
      exact spec
    · simpa only [view_mem,Fft.Canonical,Fft.cells,residue,readLimbs,restricted_read64] using canonical
    · simpa only [view_mem,RootsOfUnity.Prefix,Crypto.P256.ModAdd.RISCV64.readLimbs,restricted_read64] using roots
    · simpa only [view_mem,residue,readLimbs,restricted_read64] using factor
  · intro p h off
    rw [exclusive_cell (sc := retained keep) t p (inside p (full_held h))]
    exact ans.unchanged p h off

#print axioms viewWords
#print axioms Returned.restrict
end Crypto.Kzg.Interpolate.RISCV64
