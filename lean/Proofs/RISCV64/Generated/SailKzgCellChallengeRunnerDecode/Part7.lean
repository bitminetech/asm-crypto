import Models.KzgCellChallengeRVChunks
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

private theorem agrees_8c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x8c := by
  sail_decode16 (0x721#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x8c)

private theorem agrees_8d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x8d := by
  sail_decode16 (0xb21#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x8d)

private theorem agrees_8e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x8e := by
  sail_decode16 (0x17e1#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x8e)

private theorem agrees_8f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x8f := by
  sail_decode16 (0xfbed#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x8f)

private theorem agrees_90 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x90 := by
  sail_decode32 (0x3093703#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x90)

private theorem agrees_91 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x91 := by
  sail_decode32 (0x3000293#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x91)

private theorem agrees_92 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x92 := by
  sail_decode32 (0x25b8333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x92)

private theorem agrees_93 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x93 := by
  sail_decode16 (0x971a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x93)

private theorem agrees_94 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x94 := by
  sail_decode32 (0x3000793#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x94)

private theorem agrees_95 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x95 := by
  sail_decode32 (0x73283#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x95)

private theorem agrees_96 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x96 := by
  sail_decode32 (0x5b3023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x96)

private theorem agrees_97 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x97 := by
  sail_decode16 (0x721#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x97)

private theorem agrees_98 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x98 := by
  sail_decode16 (0xb21#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x98)

private theorem agrees_99 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x99 := by
  sail_decode16 (0x17e1#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x99)

private theorem agrees_9a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x9a := by
  sail_decode16 (0xfbed#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x9a)

private theorem agrees_9b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x9b := by
  sail_decode16 (0xb85#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x9b)

private theorem agrees_9c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x9c := by
  sail_decode16 (0xb705#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x9c)

private theorem agrees_9d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x9d := by
  sail_decode16 (0x854e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x9d)

private theorem agrees_9e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x9e := by
  sail_decode16 (0x85da#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x9e)

private theorem agrees_9f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s 0x9f := by
  sail_decode32 (0x9ebe90ef#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions[idx]!) 0x9f)

def kzgcellchallengerunnerDecodeStarts7 : List Nat := [0x8c, 0x8d, 0x8e, 0x8f, 0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f]

theorem kzgcellchallengerunnerDecodePart7 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgcellchallengerunnerDecodeStarts7) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_8c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_8d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_8e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_8f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_90 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_91 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_92 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_93 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_94 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_95 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_96 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_97 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_98 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_99 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_9a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_9b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_9c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_9d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_9e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s) (agrees_9f s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
