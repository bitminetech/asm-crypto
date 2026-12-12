import Proofs.RISCV64.Generated.SailKzgValidateG1Decode.Part0
import Proofs.RISCV64.Generated.SailKzgValidateG1Decode.Part1
import Proofs.RISCV64.Generated.SailKzgValidateG1Decode.Part2
import Proofs.RISCV64.Generated.SailKzgValidateG1Decode.Part3
import Proofs.RISCV64.Generated.SailKzgValidateG1Decode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgValidateG1Starts : List Nat := kzgvalidateg1DecodeStarts0 ++ (kzgvalidateg1DecodeStarts1 ++ (kzgvalidateg1DecodeStarts2 ++ (kzgvalidateg1DecodeStarts3 ++ (kzgvalidateg1DecodeStarts4))))

theorem kzgvalidateg1DecodeStartsComplete : some (List.range Crypto.KzgValidateG1.Image.riscvInstructions.length) = some checkedKzgValidateG1Starts := by
  decide +kernel

theorem kzgvalidateg1DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgValidateG1Starts) : (ChunkImageDecodeAt Crypto.KzgValidateG1.RISCV64.sailOperation Crypto.KzgValidateG1.RISCV64.decodeChunk Crypto.KzgValidateG1.Image.riscvInstructions) s off := by
  simp only [checkedKzgValidateG1Starts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact kzgvalidateg1DecodePart0 s profile off h0
  · exact kzgvalidateg1DecodePart1 s profile off h1
  · exact kzgvalidateg1DecodePart2 s profile off h2
  · exact kzgvalidateg1DecodePart3 s profile off h3
  · exact kzgvalidateg1DecodePart4 s profile off h4

#print axioms kzgvalidateg1DecodeStartsComplete
#print axioms kzgvalidateg1DecodeAtStarts

end Crypto.RISCV64.SailPort
