import Models.KzgFrSubImage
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

private theorem agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrSub.riscvInstructions) s 0x40 := by
  sail_decode32 (0x1053c23#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrSub.riscvInstructions[idx]!) 0x40)

private theorem agrees_41 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrSub.riscvInstructions) s 0x41 := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrSub.riscvInstructions[idx]!) 0x41)

def kzgfrsubDecodeStarts4 : List Nat := [0x40, 0x41]

theorem kzgfrsubDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfrsubDecodeStarts4) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrSub.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrSub.riscvInstructions) s) (agrees_40 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrSub.riscvInstructions) s) (agrees_41 s profile) (
      (by simp)))) off h

end Crypto.RISCV64.SailPort
