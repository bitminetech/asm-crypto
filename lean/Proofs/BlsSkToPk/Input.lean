import Proofs.BlsSkToPk.Scalar
import Proofs.P256PointLoad.WordMemory

namespace Crypto.BlsSkToPk
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.FrFromDigest (digestAt)

theorem digest_on {m n : Arm64.Memory} (a : Address)
    (valid : (⟨a,32⟩ : Region).Valid)
    (same : ∀ p, (⟨a,32⟩ : Region).Contains p → m.read8 p = n.read8 p) :
    digestAt m a = digestAt n a := by
  have h : AES128GHASH.RV64.octets m a 32 = AES128GHASH.RV64.octets n a 32 := by
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec <| same _ (caller_region_contains_offset _ valid i (List.mem_range.mp hi))
  simp only [digestAt, Vector.mk.injEq, h]

end Crypto.BlsSkToPk
