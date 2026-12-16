import Proofs.KzgFft.RISCVCode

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

private theorem agrees_4b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x4b := by
  sail_decode32 (0x415282b3#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x4b)

private theorem agrees_4c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x4c := by
  sail_decode16 (0x4305#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x4c)

private theorem agrees_4d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x4d := by
  sail_decode32 (0x531333#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x4d)

private theorem agrees_4e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x4e := by
  sail_decode16 (0xe002#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x4e)

private theorem agrees_4f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x4f := by
  sail_decode16 (0xe402#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x4f)

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x50 := by
  sail_decode16 (0xe802#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x50)

private theorem agrees_51 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x51 := by
  sail_decode16 (0xec1a#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x51)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x52 := by
  sail_decode16 (0x850a#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x52)

private theorem agrees_53 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x53 := by
  sail_decode16 (0x858a#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x53)

private theorem agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x54 := by
  sail_decode16 (0x1010#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x54)

private theorem agrees_55 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x55 := by
  sail_decode32 (0xbf6ff0ef#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x55)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x56 := by
  sail_decode16 (0x4b81#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x56)

private theorem agrees_57 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x57 := by
  sail_decode32 (0x5b9513#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x57)

private theorem agrees_58 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x58 := by
  sail_decode16 (0x9526#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x58)

private theorem agrees_59 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x59 := by
  sail_decode16 (0x100c#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x59)

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x5a := by
  sail_decode16 (0x860a#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x5a)

private theorem agrees_5b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x5b := by
  sail_decode32 (0xf17fe0ef#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x5b)

private theorem agrees_5c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x5c := by
  sail_decode32 (0x5b9293#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x5c)

private theorem agrees_5d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x5d := by
  sail_decode16 (0x92a6#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x5d)

private theorem agrees_5e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x5e := by
  sail_decode16 (0x8e8a#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x5e)

private theorem agrees_5f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x5f := by
  sail_decode16 (0x8f16#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x5f)

private theorem agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x60 := by
  sail_decode16 (0x4391#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x60)

private theorem agrees_61 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x61 := by
  sail_decode32 (0xebe03#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x61)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x62 := by
  sail_decode32 (0x1cf3023#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x62)

private theorem agrees_63 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x63 := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x63)

private theorem agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x64 := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x64)

private theorem agrees_65 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x65 := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x65)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x66 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x66)

private theorem agrees_67 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x67 := by
  sail_decode16 (0xb85#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x67)

private theorem agrees_68 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x68 := by
  sail_decode32 (0xfd2be9e3#32) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x68)

private theorem agrees_69 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x69 := by
  sail_decode16 (0x4501#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x69)

private theorem agrees_6a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x6a := by
  sail_decode16 (0x6086#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x6a)

private theorem agrees_6b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x6b := by
  sail_decode16 (0x6426#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x6b)

private theorem agrees_6c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x6c := by
  sail_decode16 (0x64c6#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x6c)

private theorem agrees_6d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x6d := by
  sail_decode16 (0x6966#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x6d)

private theorem agrees_6e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x6e := by
  sail_decode16 (0x7986#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x6e)

private theorem agrees_6f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x6f := by
  sail_decode16 (0x7a26#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x6f)

private theorem agrees_70 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x70 := by
  sail_decode16 (0x7ac6#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x70)

private theorem agrees_71 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x71 := by
  sail_decode16 (0x7b66#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x71)

private theorem agrees_72 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x72 := by
  sail_decode16 (0x6b8a#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x72)

private theorem agrees_73 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x73 := by
  sail_decode16 (0x6c2a#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x73)

private theorem agrees_74 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x74 := by
  sail_decode16 (0x6cca#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x74)

private theorem agrees_75 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x75 := by
  sail_decode16 (0x6d6a#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x75)

private theorem agrees_76 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x76 := by
  sail_decode16 (0x7d8a#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x76)

private theorem agrees_77 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x77 := by
  sail_decode16 (0x614d#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x77)

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s 0x78 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions[idx]!) 0x78)

def kzgfftDecodeStarts1 : List Nat := [0x4b, 0x4c, 0x4d, 0x4e, 0x4f, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78]

theorem kzgfftDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfftDecodeStarts1) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_4b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_4c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_4d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_4e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_4f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_50 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_51 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_52 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_53 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_54 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_55 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_56 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_57 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_58 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_59 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_5a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_5b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_5c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_5d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_5e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_5f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_60 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_61 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_62 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_63 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_64 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_65 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_66 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_67 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_68 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_69 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_6a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_6b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_6c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_6d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_6e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_6f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_70 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_71 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_72 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_73 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_74 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_75 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_76 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_77 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s) (agrees_78 s profile) (
      (by simp)))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
