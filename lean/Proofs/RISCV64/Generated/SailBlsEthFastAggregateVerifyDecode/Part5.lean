import Models.BlsEthFastAggregateVerifyImage
import Models.RISCV64SailDecodeAES

namespace Crypto.RISCV64.SailPort
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem agreeCons {P : Nat → Prop} {start : Nat} {starts : List Nat}
    (h : P start) (hs : ∀ off ∈ starts, P off) :
    ∀ off ∈ start :: starts, P off := by
  intro off hoff
  rcases List.mem_cons.mp hoff with rfl | hmem
  · exact h
  · exact hs off hmem

private theorem agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions) s 0x64 := by
  sail_decode16 (0x7d86#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions[idx]!) 0x64)

private theorem agrees_65 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions) s 0x65 := by
  sail_decode16 (0x6165#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions[idx]!) 0x65)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions) s 0x66 := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions[idx]!) 0x66)

def blsethfastaggregateverifyDecodeStarts5 : List Nat := [0x64, 0x65, 0x66]

theorem blsethfastaggregateverifyDecodePart5 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsethfastaggregateverifyDecodeStarts5) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions) s) (agrees_64 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions) s) (agrees_65 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions) s) (agrees_66 s profile) (
      (by simp))))) off h

end Crypto.RISCV64.SailPort
