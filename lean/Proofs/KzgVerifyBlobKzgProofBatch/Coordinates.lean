import Proofs.KzgVerifyBlobKzgProofBatch.HashBuffers
import Proofs.KzgVerifyBlobKzgProofBatch.Evaluation

set_option autoImplicit false
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow
open Crypto.Kzg.BatchImages.Workspace (slot)

def zs (r : BlobRow) := slot r.scratch (532480 + 288*r.count) (32*r.count)
def ys (r : BlobRow) := slot r.scratch (532480 + 320*r.count) (32*r.count)

theorem temp_base (r : BlobRow) : r.poly.base + 131072#64 = r.temp.base := by
  change r.scratch.base + 8#64 + 131072#64 = r.scratch.base + 131080#64
  rw [BitVec.add_assoc]
  rfl

theorem scalar_base (r : BlobRow) (off : Nat) :
    (slot r.scratch off (32*r.count)).base + (BitVec.ofNat 64 r.index <<< 5) =
      (slot r.scratch (off + 32*r.index) 32).base := by
  change r.scratch.base + BitVec.ofNat 64 (8+off) + _ =
    r.scratch.base + BitVec.ofNat 64 (8+(off+32*r.index))
  rw [← Nat.add_assoc,BitVec.ofNat_add (n := 64),BitVec.ofNat_add,BitVec.ofNat_mul]
  bv_omega

theorem z_base (r : BlobRow) : r.zs.base + (BitVec.ofNat 64 r.index <<< 5) = r.z.base :=
  r.scalar_base _

theorem y_base (r : BlobRow) : r.ys.base + (BitVec.ofNat 64 r.index <<< 5) = r.y.base :=
  r.scalar_base _

#print axioms temp_base
#print axioms scalar_base
#print axioms z_base
#print axioms y_base
end Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow
