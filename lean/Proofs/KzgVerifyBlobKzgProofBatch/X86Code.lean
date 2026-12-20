import Models.KzgVerifyBlobKzgProofBatchImage
import Proofs.KzgBatchImages.Layout
import Proofs.KzgBatchImages.X86Decode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.BatchImages (layout shaCalls)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk flow)

theorem x86Layout :
    layout decodeChunk X86.Instr.len flow x86Instructions x86Calls = true := by
  decide +kernel

#print axioms x86Layout

theorem x86ShaPlacements :
    shaCalls decodeChunk X86.Instr.len flow x86Instructions x86ShaIndex x86ShaCalls = true := by
  decide +kernel

#print axioms x86ShaPlacements

theorem x86ADXLayout :
    layout decodeChunk X86.Instr.len flow x86ADXInstructions x86ADXCalls = true := by
  decide +kernel

#print axioms x86ADXLayout

theorem x86ADXShaPlacements :
    shaCalls decodeChunk X86.Instr.len flow x86ADXInstructions x86ADXShaIndex x86ADXShaCalls = true := by
  decide +kernel

#print axioms x86ADXShaPlacements

end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
