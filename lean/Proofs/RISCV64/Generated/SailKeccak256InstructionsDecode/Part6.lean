import Models.RISCV64SailDecodeKeccak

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

private theorem agrees_1c2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1c2 := by
  sail_decode16 (0x6802#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1c2)

private theorem agrees_1c3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1c3 := by
  sail_decode32 (0xf84833#32) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1c3)

private theorem agrees_1c4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1c4 := by
  sail_decode16 (0xe042#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1c4)

private theorem agrees_1c5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1c5 := by
  sail_decode16 (0x8a1#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1c5)

private theorem agrees_1c6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1c6 := by
  sail_decode16 (0x15fd#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1c6)

private theorem agrees_1c7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1c7 := by
  sail_decode32 (0xb8059ae3#32) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1c7)

private theorem agrees_1c8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1c8 := by
  sail_decode16 (0x729a#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1c8)

private theorem agrees_1c9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1c9 := by
  sail_decode32 (0x8800e13#32) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1c9)

private theorem agrees_1ca (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1ca := by
  sail_decode32 (0xae0289e3#32) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1ca)

private theorem agrees_1cb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1cb := by
  sail_decode16 (0x75ba#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1cb)

private theorem agrees_1cc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1cc := by
  sail_decode16 (0x6282#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1cc)

private theorem agrees_1cd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1cd := by
  sail_decode16 (0x6322#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1cd)

private theorem agrees_1ce (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1ce := by
  sail_decode16 (0x63c2#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1ce)

private theorem agrees_1cf (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1cf := by
  sail_decode16 (0x6e62#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1cf)

private theorem agrees_1d0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1d0 := by
  sail_decode32 (0x55b023#32) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1d0)

private theorem agrees_1d1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1d1 := by
  sail_decode32 (0x65b423#32) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1d1)

private theorem agrees_1d2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1d2 := by
  sail_decode32 (0x75b823#32) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1d2)

private theorem agrees_1d3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1d3 := by
  sail_decode32 (0x1c5bc23#32) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1d3)

private theorem agrees_1d4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1d4 := by
  sail_decode16 (0x4501#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1d4)

private theorem agrees_1d5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1d5 := by
  sail_decode16 (0x615d#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1d5)

private theorem agrees_1d6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s 0x1d6 := by
  sail_decode16 (0x8082#16) in s under profile as keccakInstruction
    agrees ((fun idx => Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions[idx]!) 0x1d6)

def keccak256instructionsDecodeStarts6 : List Nat := [0x1c2, 0x1c3, 0x1c4, 0x1c5, 0x1c6, 0x1c7, 0x1c8, 0x1c9, 0x1ca, 0x1cb, 0x1cc, 0x1cd, 0x1ce, 0x1cf, 0x1d0, 0x1d1, 0x1d2, 0x1d3, 0x1d4, 0x1d5, 0x1d6]

theorem keccak256instructionsDecodePart6 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ keccak256instructionsDecodeStarts6) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1c2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1c3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1c4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1c5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1c6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1c7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1c8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1c9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1ca s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1cb s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1cc s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1cd s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1ce s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1cf s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1d0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1d1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1d2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1d3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1d4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1d5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s) (agrees_1d6 s profile) (
      (by simp))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
