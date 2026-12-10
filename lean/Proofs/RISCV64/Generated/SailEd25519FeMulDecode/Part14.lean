import Models.RISCV64SailDecodePoly
import Models.Ed25519FeMulImage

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

private theorem agrees_e0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xe0 := by
  sail_decode32 (0x57b2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xe0)

private theorem agrees_e1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xe1 := by
  sail_decode16 (0x9816#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xe1)

private theorem agrees_e2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xe2 := by
  sail_decode32 (0x5832b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xe2)

private theorem agrees_e3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xe3 := by
  sail_decode32 (0x31282b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xe3)

private theorem agrees_e4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xe4 := by
  sail_decode16 (0x9696#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xe4)

private theorem agrees_e5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xe5 := by
  sail_decode16 (0xe114#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xe5)

private theorem agrees_e6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xe6 := by
  sail_decode16 (0xe518#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xe6)

private theorem agrees_e7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xe7 := by
  sail_decode16 (0xe91c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xe7)

private theorem agrees_e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xe8 := by
  sail_decode32 (0x1053c23#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xe8)

private theorem agrees_e9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xe9 := by
  sail_decode16 (0x4501#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xe9)

private theorem agrees_ea (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xea := by
  sail_decode16 (0x6121#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xea)

private theorem agrees_eb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0xeb := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0xeb)

def ed25519femulDecodeStarts14 : List Nat := [0xe0, 0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xeb]

theorem ed25519femulDecodePart14 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519femulDecodeStarts14) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_e0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_e1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_e2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_e3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_e4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_e5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_e6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_e7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_e8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_e9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_ea s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_eb s profile) (
      (by simp)))))))))))))) off h

end Crypto.RISCV64.SailPort
