import Proofs.Secp256k1PointMul.Code
import Models.Secp256k1PointMulImage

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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x4b := by
  sail_decode32 (0x3be03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x4b)

private theorem agrees_4c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x4c := by
  sail_decode32 (0x603be83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x4c)

private theorem agrees_4d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x4d := by
  sail_decode32 (0x1ceceb3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x4d)

private theorem agrees_4e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x4e := by
  sail_decode32 (0x5efeb3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x4e)

private theorem agrees_4f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x4f := by
  sail_decode32 (0x1de4e33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x4f)

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x50 := by
  sail_decode32 (0x1c3b023#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x50)

private theorem agrees_51 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x51 := by
  sail_decode16 (0x321#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x51)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x52 := by
  sail_decode32 (0x6000f13#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x52)

private theorem agrees_53 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x53 := by
  sail_decode32 (0xfde36fe3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x53)

private theorem agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x54 := by
  sail_decode16 (0x19fd#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x54)

private theorem agrees_55 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x55 := by
  sail_decode32 (0xfa09d7e3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x55)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x56 := by
  sail_decode16 (0x6282#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x56)

private theorem agrees_57 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x57 := by
  sail_decode32 (0x54b023#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x57)

private theorem agrees_58 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x58 := by
  sail_decode16 (0x62a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x58)

private theorem agrees_59 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x59 := by
  sail_decode32 (0x54b423#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x59)

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x5a := by
  sail_decode16 (0x62c2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x5a)

private theorem agrees_5b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x5b := by
  sail_decode32 (0x54b823#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x5b)

private theorem agrees_5c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x5c := by
  sail_decode16 (0x62e2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x5c)

private theorem agrees_5d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x5d := by
  sail_decode32 (0x54bc23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x5d)

private theorem agrees_5e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x5e := by
  sail_decode16 (0x7282#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x5e)

private theorem agrees_5f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x5f := by
  sail_decode32 (0x254b023#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x5f)

private theorem agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x60 := by
  sail_decode16 (0x72a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x60)

private theorem agrees_61 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x61 := by
  sail_decode32 (0x254b423#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x61)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x62 := by
  sail_decode16 (0x72c2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x62)

private theorem agrees_63 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x63 := by
  sail_decode32 (0x254b823#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x63)

private theorem agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x64 := by
  sail_decode16 (0x72e2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x64)

private theorem agrees_65 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x65 := by
  sail_decode32 (0x254bc23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x65)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x66 := by
  sail_decode16 (0x6286#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x66)

private theorem agrees_67 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x67 := by
  sail_decode32 (0x454b023#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x67)

private theorem agrees_68 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x68 := by
  sail_decode16 (0x62a6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x68)

private theorem agrees_69 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x69 := by
  sail_decode32 (0x454b423#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x69)

private theorem agrees_6a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x6a := by
  sail_decode16 (0x62c6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x6a)

private theorem agrees_6b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x6b := by
  sail_decode32 (0x454b823#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x6b)

private theorem agrees_6c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x6c := by
  sail_decode16 (0x62e6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x6c)

private theorem agrees_6d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x6d := by
  sail_decode32 (0x454bc23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x6d)

private theorem agrees_6e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x6e := by
  sail_decode16 (0x7092#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x6e)

private theorem agrees_6f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x6f := by
  sail_decode16 (0x7432#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x6f)

private theorem agrees_70 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x70 := by
  sail_decode16 (0x74d2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x70)

private theorem agrees_71 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x71 := by
  sail_decode16 (0x7972#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x71)

private theorem agrees_72 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x72 := by
  sail_decode16 (0x6996#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x72)

private theorem agrees_73 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x73 := by
  sail_decode16 (0x6a36#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x73)

private theorem agrees_74 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x74 := by
  sail_decode16 (0x6ad6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x74)

private theorem agrees_75 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x75 := by
  sail_decode16 (0x6b76#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x75)

private theorem agrees_76 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x76 := by
  sail_decode16 (0x7b96#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x76)

private theorem agrees_77 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x77 := by
  sail_decode16 (0x7c36#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x77)

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x78 := by
  sail_decode16 (0x7cd6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x78)

private theorem agrees_79 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x79 := by
  sail_decode16 (0x7d76#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x79)

private theorem agrees_7a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x7a := by
  sail_decode16 (0x6d9a#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x7a)

private theorem agrees_7b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x7b := by
  sail_decode16 (0x6159#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x7b)

private theorem agrees_7c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s 0x7c := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions[idx]!) 0x7c)

def secp256k1pointmulDecodeStarts1 : List Nat := [0x4b, 0x4c, 0x4d, 0x4e, 0x4f, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x7b, 0x7c]

theorem secp256k1pointmulDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ secp256k1pointmulDecodeStarts1) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_4b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_4c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_4d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_4e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_4f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_50 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_51 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_52 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_53 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_54 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_55 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_56 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_57 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_58 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_59 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_5a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_5b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_5c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_5d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_5e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_5f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_60 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_61 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_62 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_63 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_64 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_65 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_66 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_67 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_68 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_69 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_6a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_6b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_6c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_6d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_6e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_6f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_70 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_71 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_72 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_73 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_74 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_75 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_76 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_77 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_78 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_79 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_7a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_7b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s) (agrees_7c s profile) (
      (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
