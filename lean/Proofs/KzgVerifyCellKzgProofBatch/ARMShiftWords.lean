import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftCopy
import Proofs.KzgVerifyCellKzgProofBatch.ShiftProgress

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
open Arm64 (Memory State)
open Crypto.Baseline (Address Region)
open Crypto.BlsG1Neg (copyRegion disjoint_words_unchanged)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem both_eq (m : Memory) (p q : Address)
    (src : (copyRegion p 4).Valid) (dst : (copyRegion q 4).Valid)
    (apart : (copyRegion p 4).Disjoint (copyRegion q 4)) :
    both m p q = Totals.copied m p q := by
  have short : (copyRegion q 2).Valid := by
    change q.toNat + 32 ≤ 2^64 at dst
    change q.toNat + 16 ≤ 2^64
    omega
  have sep : (copyRegion p 4).Disjoint (copyRegion q 2) := by
    intro x hit
    exact apart x ⟨hit.1,hit.2.1,lt_trans hit.2.2 (by change q.toNat + 16 < q.toNat + 32; omega)⟩
  have read := disjoint_words_unchanged (m := m)
    (fun i => m.read64 (p + BitVec.ofNat 64 (8 * i))) src short sep
  have lo := read 2
  have hi := read 3
  simp [writeWords] at lo hi
  simp [both,two,Totals.copied,writeWords,BitVec.add_assoc,lo,hi]

#print axioms both_eq
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
