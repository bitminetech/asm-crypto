import Proofs.BlsFpFromBytes64.X86Invocation
import Proofs.HMACSHA256.RegionSlice
import Proofs.BlsFpMul.X86Access

namespace Crypto.BlsFpFromBytes64.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpMul.X86_64 (DataPermitted)

theorem read_window {a : Authority} {r : Region} (valid : r.Valid)
    (granted : CanRead r a) (off width : Nat) (fits : off + width ≤ r.bytes) :
    DataPermitted a ⟨false, r.base + BitVec.ofNat 64 off, width⟩ := by
  rintro p ⟨j, hj, rfl⟩
  change j < width at hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact granted _ (caller_region_contains_offset _ valid _ (by omega))

theorem write_window {a : Authority} {r : Region} (valid : r.Valid)
    (granted : CanWrite r a) (off width : Nat) (fits : off + width ≤ r.bytes) :
    DataPermitted a ⟨true, r.base + BitVec.ofNat 64 off, width⟩ := by
  rintro p ⟨j, hj, rfl⟩
  change j < width at hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact granted _ (caller_region_contains_offset _ valid _ (by omega))

end Crypto.BlsFpFromBytes64.X86_64
