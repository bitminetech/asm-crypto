import Models.KzgRecoverCellsAndKzgProofsImage
import Proofs.KzgBatchImages.Layout
import Proofs.KzgBatchImages.X86Decode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64

open Crypto.KzgRecoverCellsAndKzgProofs.Image
open Crypto.Kzg.BatchImages (layout shaCalls)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk flow)

theorem x86Layout :
    layout decodeChunk X86.Instr.len flow x86Instructions x86Calls = true := by
  decide +kernel

#print axioms x86Layout

theorem x86ADXLayout :
    layout decodeChunk X86.Instr.len flow x86ADXInstructions x86ADXCalls = true := by
  decide +kernel

#print axioms x86ADXLayout

end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64
