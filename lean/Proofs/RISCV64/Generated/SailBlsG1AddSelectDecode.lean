import Proofs.RISCV64.Generated.SailBlsG1AddSelectDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1AddSelectDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1AddSelectStarts : List Nat := blsg1addselectDecodeStarts0 ++ (blsg1addselectDecodeStarts1)

theorem blsg1addselectDecodeStartsComplete : some (List.range Crypto.BlsG1Add.riscvSelectInstructions.length) = some checkedBlsG1AddSelectStarts := by
  decide +kernel

theorem blsg1addselectDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1AddSelectStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1Add.riscvSelectInstructions) s off := by
  simp only [checkedBlsG1AddSelectStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsg1addselectDecodePart0 s profile off h0
  · exact blsg1addselectDecodePart1 s profile off h1

#print axioms blsg1addselectDecodeStartsComplete
#print axioms blsg1addselectDecodeAtStarts

end Crypto.RISCV64.SailPort
