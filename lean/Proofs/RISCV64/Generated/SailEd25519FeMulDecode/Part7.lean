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

private theorem agrees_70 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x70 := by
  sail_decode32 (0x3c702b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x70)

private theorem agrees_71 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x71 := by
  sail_decode32 (0x3c73333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x71)

private theorem agrees_72 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x72 := by
  sail_decode16 (0x9e96#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x72)

private theorem agrees_73 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x73 := by
  sail_decode32 (0x5eb3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x73)

private theorem agrees_74 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x74 := by
  sail_decode16 (0x931e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x74)

private theorem agrees_75 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x75 := by
  sail_decode16 (0x9f1a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x75)

private theorem agrees_76 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x76 := by
  sail_decode32 (0x6f33b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x76)

private theorem agrees_77 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x77 := by
  sail_decode16 (0x9f9e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x77)

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x78 := by
  sail_decode32 (0x2c782b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x78)

private theorem agrees_79 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x79 := by
  sail_decode32 (0x2c7b333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x79)

private theorem agrees_7a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x7a := by
  sail_decode16 (0x9e96#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x7a)

private theorem agrees_7b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x7b := by
  sail_decode32 (0x5eb3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x7b)

private theorem agrees_7c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x7c := by
  sail_decode16 (0x931e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x7c)

private theorem agrees_7d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x7d := by
  sail_decode16 (0x9f1a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x7d)

private theorem agrees_7e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x7e := by
  sail_decode32 (0x6f33b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x7e)

private theorem agrees_7f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s 0x7f := by
  sail_decode16 (0x9f9e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions[idx]!) 0x7f)

def ed25519femulDecodeStarts7 : List Nat := [0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x7b, 0x7c, 0x7d, 0x7e, 0x7f]

theorem ed25519femulDecodePart7 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519femulDecodeStarts7) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_70 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_71 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_72 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_73 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_74 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_75 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_76 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_77 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_78 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_79 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_7a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_7b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_7c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_7d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_7e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.FeMul.RISCV64.instructions) s) (agrees_7f s profile) (
      (by simp)))))))))))))))))) off h

end Crypto.RISCV64.SailPort
