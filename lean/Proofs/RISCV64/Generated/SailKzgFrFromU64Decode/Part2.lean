import Models.KzgFrFromU64Image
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

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 0x20 := by
  sail_decode16 (0x6b66#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[idx]!) 0x20)

private theorem agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 0x21 := by
  sail_decode16 (0x7b86#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[idx]!) 0x21)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 0x22 := by
  sail_decode16 (0x7c26#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[idx]!) 0x22)

private theorem agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 0x23 := by
  sail_decode16 (0x7cc6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[idx]!) 0x23)

private theorem agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 0x24 := by
  sail_decode16 (0x7d66#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[idx]!) 0x24)

private theorem agrees_25 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 0x25 := by
  sail_decode16 (0x6d8a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[idx]!) 0x25)

private theorem agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 0x26 := by
  sail_decode16 (0x6149#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[idx]!) 0x26)

private theorem agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 0x27 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[idx]!) 0x27)

def kzgfrfromu64DecodeStarts2 : List Nat := [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]

theorem kzgfrfromu64DecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfrfromu64DecodeStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (agrees_20 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (agrees_21 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (agrees_22 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (agrees_23 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (agrees_24 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (agrees_25 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (agrees_26 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (agrees_27 s profile) (
      (by simp)))))))))) off h

end Crypto.RISCV64.SailPort
