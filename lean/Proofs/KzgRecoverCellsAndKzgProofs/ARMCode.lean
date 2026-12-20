import Models.KzgRecoverCellsAndKzgProofsImage
import Proofs.KzgBatchImages.Layout
import Proofs.Poly1305.ARM64Code

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64

open Crypto.KzgRecoverCellsAndKzgProofs.Image
open Crypto.Kzg.BatchImages (layout shaCalls)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (flow)

theorem arm64Layout :
    layout decodeChunk (fun _ => 4) flow arm64Instructions arm64Calls = true := by
  decide +kernel

#print axioms arm64Layout

end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64
