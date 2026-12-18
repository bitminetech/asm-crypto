import Proofs.BlsG2Double.Representation
import Proofs.HMACSHA256.RegionSlice

set_option autoImplicit false

namespace Crypto.BlsG2Decode

open Crypto.Baseline (Address)
open Crypto.BlsFp6Neg (fp2_bytes_agree readFp2)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)

/-- Preserving the 288 source bytes preserves the exact six field encodings,
    including on inputs which are not representatives of affine points. -/
theorem point_frame {start final : Arm64.Memory} {addr : Address}
    (valid : (pointRegion addr).Valid)
    (same : ∀ p, (pointRegion addr).Contains p → final.cells p = start.cells p) :
    readPoint final addr = readPoint start addr := by
  have coord (off : Nat) (fits : off + 96 ≤ 288) :
      readFp2 final (addr + BitVec.ofNat 64 off) = readFp2 start (addr + BitVec.ofNat 64 off) :=
    fp2_bytes_agree _ _ (regionSlice_valid _ off 96 valid fits)
      (fun p held => same p (regionSlice_inside _ off 96 valid fits p held))
  have first := coord 0 (by decide)
  simp only [BitVec.add_zero] at first
  unfold readPoint
  rw [first, coord 96 (by decide), coord 192 (by decide)]

#print axioms point_frame

end Crypto.BlsG2Decode
