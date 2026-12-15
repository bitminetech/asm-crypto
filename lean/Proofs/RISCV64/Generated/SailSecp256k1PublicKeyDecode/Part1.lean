import Proofs.Secp256k1PublicKey.Code
import Models.Secp256k1PublicKeyImage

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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x4b := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x4b)

private theorem agrees_4c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x4c := by
  sail_decode16 (0x7a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x4c)

private theorem agrees_4d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x4d := by
  sail_decode32 (0x164cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x4d)

private theorem agrees_4e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x4e := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x4e)

private theorem agrees_4f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x4f := by
  sail_decode16 (0x7a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x4f)

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x50 := by
  sail_decode32 (0x174cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x50)

private theorem agrees_51 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x51 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x51)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x52 := by
  sail_decode32 (0x184c703#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x52)

private theorem agrees_53 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x53 := by
  sail_decode16 (0x722#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x53)

private theorem agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x54 := by
  sail_decode32 (0x194cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x54)

private theorem agrees_55 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x55 := by
  sail_decode32 (0x1f76733#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x55)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x56 := by
  sail_decode16 (0x722#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x56)

private theorem agrees_57 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x57 := by
  sail_decode32 (0x1a4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x57)

private theorem agrees_58 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x58 := by
  sail_decode32 (0x1f76733#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x58)

private theorem agrees_59 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x59 := by
  sail_decode16 (0x722#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x59)

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x5a := by
  sail_decode32 (0x1b4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x5a)

private theorem agrees_5b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x5b := by
  sail_decode32 (0x1f76733#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x5b)

private theorem agrees_5c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x5c := by
  sail_decode16 (0x722#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x5c)

private theorem agrees_5d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x5d := by
  sail_decode32 (0x1c4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x5d)

private theorem agrees_5e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x5e := by
  sail_decode32 (0x1f76733#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x5e)

private theorem agrees_5f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x5f := by
  sail_decode16 (0x722#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x5f)

private theorem agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x60 := by
  sail_decode32 (0x1d4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x60)

private theorem agrees_61 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x61 := by
  sail_decode32 (0x1f76733#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x61)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x62 := by
  sail_decode16 (0x722#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x62)

private theorem agrees_63 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x63 := by
  sail_decode32 (0x1e4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x63)

private theorem agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x64 := by
  sail_decode32 (0x1f76733#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x64)

private theorem agrees_65 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x65 := by
  sail_decode16 (0x722#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x65)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x66 := by
  sail_decode32 (0x1f4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x66)

private theorem agrees_67 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x67 := by
  sail_decode32 (0x1f76733#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x67)

private theorem agrees_68 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x68 := by
  sail_decode32 (0xf76533#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x68)

private theorem agrees_69 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x69 := by
  sail_decode32 (0x1056533#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x69)

private theorem agrees_6a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x6a := by
  sail_decode32 (0x1156533#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x6a)

private theorem agrees_6b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x6b := by
  sail_decode32 (0xa03533#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x6b)

private theorem agrees_6c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x6c := by
  sail_decode32 (0x3f17#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x6c)

private theorem agrees_6d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x6d := by
  sail_decode32 (0xc38f0f13#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x6d)

private theorem agrees_6e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x6e := by
  sail_decode32 (0xf3303#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x6e)

private theorem agrees_6f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x6f := by
  sail_decode32 (0x6735b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x6f)

private theorem agrees_70 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x70 := by
  sail_decode32 (0x8f3303#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x70)

private theorem agrees_71 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x71 := by
  sail_decode32 (0x67b3b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x71)

private theorem agrees_72 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x72 := by
  sail_decode32 (0x40678e33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x72)

private theorem agrees_73 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x73 := by
  sail_decode32 (0xbe3e33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x73)

private theorem agrees_74 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x74 := by
  sail_decode32 (0x1c3e5b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x74)

private theorem agrees_75 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x75 := by
  sail_decode32 (0x10f3303#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x75)

private theorem agrees_76 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x76 := by
  sail_decode32 (0x6833b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x76)

private theorem agrees_77 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x77 := by
  sail_decode32 (0x40680e33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x77)

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x78 := by
  sail_decode32 (0xbe3e33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x78)

private theorem agrees_79 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x79 := by
  sail_decode32 (0x1c3e5b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x79)

private theorem agrees_7a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x7a := by
  sail_decode32 (0x18f3303#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x7a)

private theorem agrees_7b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x7b := by
  sail_decode32 (0x68b3b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x7b)

private theorem agrees_7c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x7c := by
  sail_decode32 (0x40688e33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x7c)

private theorem agrees_7d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x7d := by
  sail_decode32 (0xbe3e33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x7d)

private theorem agrees_7e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x7e := by
  sail_decode32 (0x1c3e5b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x7e)

private theorem agrees_7f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x7f := by
  sail_decode16 (0x8de9#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x7f)

private theorem agrees_80 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x80 := by
  sail_decode16 (0x4511#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x80)

private theorem agrees_81 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x81 := by
  sail_decode32 (0x18058763#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x81)

private theorem agrees_82 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x82 := by
  sail_decode16 (0xe03a#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x82)

private theorem agrees_83 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x83 := by
  sail_decode16 (0xe43e#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x83)

private theorem agrees_84 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x84 := by
  sail_decode16 (0xe842#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x84)

private theorem agrees_85 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x85 := by
  sail_decode16 (0xec46#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x85)

private theorem agrees_86 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x86 := by
  sail_decode32 (0x3317#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x86)

private theorem agrees_87 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x87 := by
  sail_decode32 (0xc4430313#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x87)

private theorem agrees_88 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x88 := by
  sail_decode32 (0x33283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x88)

private theorem agrees_89 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x89 := by
  sail_decode16 (0xf016#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x89)

private theorem agrees_8a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x8a := by
  sail_decode32 (0x833283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x8a)

private theorem agrees_8b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x8b := by
  sail_decode16 (0xf416#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x8b)

private theorem agrees_8c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x8c := by
  sail_decode32 (0x1033283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x8c)

private theorem agrees_8d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x8d := by
  sail_decode16 (0xf816#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x8d)

private theorem agrees_8e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x8e := by
  sail_decode32 (0x1833283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x8e)

private theorem agrees_8f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x8f := by
  sail_decode16 (0xfc16#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x8f)

private theorem agrees_90 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x90 := by
  sail_decode32 (0x2033283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x90)

private theorem agrees_91 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x91 := by
  sail_decode16 (0xe096#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x91)

private theorem agrees_92 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x92 := by
  sail_decode32 (0x2833283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x92)

private theorem agrees_93 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x93 := by
  sail_decode16 (0xe496#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x93)

private theorem agrees_94 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x94 := by
  sail_decode32 (0x3033283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x94)

private theorem agrees_95 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x95 := by
  sail_decode16 (0xe896#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x95)

def secp256k1publickeyDecodeStarts1 : List Nat := [0x4b, 0x4c, 0x4d, 0x4e, 0x4f, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x7b, 0x7c, 0x7d, 0x7e, 0x7f, 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f, 0x90, 0x91, 0x92, 0x93, 0x94, 0x95]

theorem secp256k1publickeyDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ secp256k1publickeyDecodeStarts1) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_4b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_4c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_4d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_4e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_4f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_50 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_51 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_52 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_53 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_54 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_55 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_56 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_57 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_58 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_59 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_5a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_5b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_5c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_5d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_5e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_5f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_60 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_61 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_62 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_63 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_64 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_65 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_66 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_67 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_68 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_69 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_6a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_6b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_6c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_6d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_6e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_6f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_70 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_71 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_72 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_73 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_74 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_75 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_76 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_77 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_78 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_79 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_7a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_7b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_7c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_7d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_7e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_7f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_80 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_81 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_82 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_83 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_84 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_85 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_86 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_87 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_88 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_89 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_8a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_8b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_8c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_8d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_8e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_8f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_90 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_91 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_92 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_93 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_94 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_95 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
