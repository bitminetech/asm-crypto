import Models.KzgFrToBytesImage
import Models.RISCV64SailDecodePoly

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

private theorem agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions) s 0x60 := by
  sail_decode16 (0x7d66#16) in s under profile as polyInstruction
    agrees ((fun index => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions[index]!) 0x60)

private theorem agrees_61 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions) s 0x61 := by
  sail_decode16 (0x6d8a#16) in s under profile as polyInstruction
    agrees ((fun index => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions[index]!) 0x61)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions) s 0x62 := by
  sail_decode16 (0x6149#16) in s under profile as polyInstruction
    agrees ((fun index => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions[index]!) 0x62)

private theorem agrees_63 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions) s 0x63 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun index => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions[index]!) 0x63)

def kzgfrtobytesDecodeStarts6 : List Nat := [0x60, 0x61, 0x62, 0x63]

theorem kzgfrtobytesDecodePart6 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfrtobytesDecodeStarts6) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions) s) (agrees_60 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions) s) (agrees_61 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions) s) (agrees_62 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions) s) (agrees_63 s profile) (
      (by simp)))))) off h

end Crypto.RISCV64.SailPort
