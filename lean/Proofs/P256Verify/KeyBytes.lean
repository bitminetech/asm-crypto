import Proofs.P256PointLoad.ByteView
import Proofs.P256Verify.PointMemory

namespace Crypto.P256.Verify
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Baseline (Region)

theorem input_equal {r : Region} {m n : Arm64.Memory} (valid : r.Valid) (width : r.bytes = 65)
    (same : ∀ p, r.Contains p → m.cells p = n.cells p) : PointLoad.bytesAt m r.base = PointLoad.bytesAt n r.base := by
  apply Vector.toArray_inj.mp
  unfold PointLoad.bytesAt AES128GHASH.RV64.octets
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i h
  have hit := caller_region_contains_offset r valid i (by rw [width]; exact List.mem_range.mp h)
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (same _ hit))

end Crypto.P256.Verify
