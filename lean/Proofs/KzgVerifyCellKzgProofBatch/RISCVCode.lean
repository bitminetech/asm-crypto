import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode
import Models.KzgVerifyCellKzgProofBatchImage
import Proofs.KzgBatchImages.Layout
import Proofs.AES128CTR.RISCV64Code

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64

open Crypto.KzgVerifyCellKzgProofBatch.Image
open Crypto.Kzg.BatchImages (layout shaCalls)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)

theorem riscvLayout :
    layout decodeChunk Op.width flow riscvInstructions riscvCalls = true := by
  decide +kernel

#print axioms riscvLayout

open Crypto.RISCV64.SailPort

theorem wrapper_sail (s : RegisterMachine) (profile : DecodeProfile s)
    (index : Nat) (inside : index < riscvInstructions.length) :
    ChunkImageDecodeAt aesInstruction decodeChunk riscvInstructions s index := by
  apply kzgverifycellkzgproofbatchDecodeAtStarts s profile
  rw [← Option.some.inj kzgverifycellkzgproofbatchDecodeStartsComplete]
  exact List.mem_range.mpr inside

#print axioms wrapper_sail

end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64
