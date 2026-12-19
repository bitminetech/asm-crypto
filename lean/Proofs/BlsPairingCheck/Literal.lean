import Proofs.BlsPairingCheck.Grants
import Proofs.BlsFp6Neg.NestedMemory

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem Keeps.literal {l : Layout} {area r : Region} {m n : Arm64.Memory}
    (h : Keeps l area m n) (valid : r.Valid) (size : r.bytes = 48)
    (away : ∀ p, r.Contains p → ¬internal l area p) : readWords n r.base = readWords m r.base := by
  apply words_from_read
  intro i
  have same : n.read64 (r.base + BitVec.ofNat 64 (8 * i.val)) =
      m.read64 (r.base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply h
    apply away
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply caller_region_contains_offset _ valid
    have := i.isLt
    have := j.isLt
    omega
  rw [same]
  fin_cases i <;> simp [readWords,nthWord,BitVec.add_zero]

#print axioms Keeps.literal

end Crypto.BlsPairingCheck
