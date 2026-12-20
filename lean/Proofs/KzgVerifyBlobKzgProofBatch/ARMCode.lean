import Models.KzgVerifyBlobKzgProofBatchImage
import Proofs.KzgBatchImages.Layout
import Proofs.Poly1305.ARM64Code

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.BatchImages (layout shaCalls)
open Crypto.Keccak256.ARM64 (decodeChunk)
private def flow (pc : Nat) (i : Arm64.Instr) : Option Crypto.HMACSHA256.Flow :=
  match i with
  | .ldrLit .W64 false .x9 _ => some .next
  | _ => Crypto.Poly1305.ARM64.flow pc i

theorem arm64Layout :
    layout decodeChunk (fun _ => 4) flow arm64Instructions arm64Calls = true := by
  decide +kernel

#print axioms arm64Layout

theorem arm64ShaPlacements :
    shaCalls decodeChunk (fun _ => 4) flow arm64Instructions arm64ShaIndex arm64ShaCalls = true := by
  decide +kernel

#print axioms arm64ShaPlacements

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
