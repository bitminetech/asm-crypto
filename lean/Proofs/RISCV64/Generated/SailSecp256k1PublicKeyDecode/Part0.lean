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

private theorem agrees_0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x0 := by
  sail_decode16 (0x7165#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x0)

private theorem agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x1 := by
  sail_decode16 (0xf206#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x1)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x2 := by
  sail_decode16 (0xf622#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x2)

private theorem agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x3 := by
  sail_decode16 (0xfa26#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x3)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x4 := by
  sail_decode16 (0xfe4a#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x4)

private theorem agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x5 := by
  sail_decode16 (0xe2ce#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x5)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x6 := by
  sail_decode16 (0xe6d2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x6)

private theorem agrees_7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x7 := by
  sail_decode16 (0xead6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x7)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x8 := by
  sail_decode16 (0xeeda#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x8)

private theorem agrees_9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x9 := by
  sail_decode16 (0xf2de#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x9)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xa := by
  sail_decode16 (0xf6e2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xa)

private theorem agrees_b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xb := by
  sail_decode16 (0xfae6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xb)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xc := by
  sail_decode16 (0xfeea#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xc)

private theorem agrees_d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xd := by
  sail_decode16 (0xe36e#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xd)

private theorem agrees_e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xe := by
  sail_decode16 (0x84aa#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xe)

private theorem agrees_f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xf := by
  sail_decode16 (0x892e#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xf)

private theorem agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x10 := by
  sail_decode32 (0x4c883#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x10)

private theorem agrees_11 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x11 := by
  sail_decode16 (0x8a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x11)

private theorem agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x12 := by
  sail_decode32 (0x14cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x12)

private theorem agrees_13 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x13 := by
  sail_decode32 (0x1f8e8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x13)

private theorem agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x14 := by
  sail_decode16 (0x8a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x14)

private theorem agrees_15 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x15 := by
  sail_decode32 (0x24cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x15)

private theorem agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x16 := by
  sail_decode32 (0x1f8e8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x16)

private theorem agrees_17 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x17 := by
  sail_decode16 (0x8a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x17)

private theorem agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x18 := by
  sail_decode32 (0x34cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x18)

private theorem agrees_19 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x19 := by
  sail_decode32 (0x1f8e8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x19)

private theorem agrees_1a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x1a := by
  sail_decode16 (0x8a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x1a)

private theorem agrees_1b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x1b := by
  sail_decode32 (0x44cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x1b)

private theorem agrees_1c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x1c := by
  sail_decode32 (0x1f8e8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x1c)

private theorem agrees_1d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x1d := by
  sail_decode16 (0x8a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x1d)

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x1e := by
  sail_decode32 (0x54cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x1e)

private theorem agrees_1f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x1f := by
  sail_decode32 (0x1f8e8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x1f)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x20 := by
  sail_decode16 (0x8a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x20)

private theorem agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x21 := by
  sail_decode32 (0x64cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x21)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x22 := by
  sail_decode32 (0x1f8e8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x22)

private theorem agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x23 := by
  sail_decode16 (0x8a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x23)

private theorem agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x24 := by
  sail_decode32 (0x74cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x24)

private theorem agrees_25 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x25 := by
  sail_decode32 (0x1f8e8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x25)

private theorem agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x26 := by
  sail_decode32 (0x84c803#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x26)

private theorem agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x27 := by
  sail_decode16 (0x822#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x27)

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x28 := by
  sail_decode32 (0x94cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x28)

private theorem agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x29 := by
  sail_decode32 (0x1f86833#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x29)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x2a := by
  sail_decode16 (0x822#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x2a)

private theorem agrees_2b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x2b := by
  sail_decode32 (0xa4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x2b)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x2c := by
  sail_decode32 (0x1f86833#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x2c)

private theorem agrees_2d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x2d := by
  sail_decode16 (0x822#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x2d)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x2e := by
  sail_decode32 (0xb4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x2e)

private theorem agrees_2f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x2f := by
  sail_decode32 (0x1f86833#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x2f)

private theorem agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x30 := by
  sail_decode16 (0x822#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x30)

private theorem agrees_31 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x31 := by
  sail_decode32 (0xc4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x31)

private theorem agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x32 := by
  sail_decode32 (0x1f86833#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x32)

private theorem agrees_33 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x33 := by
  sail_decode16 (0x822#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x33)

private theorem agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x34 := by
  sail_decode32 (0xd4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x34)

private theorem agrees_35 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x35 := by
  sail_decode32 (0x1f86833#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x35)

private theorem agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x36 := by
  sail_decode16 (0x822#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x36)

private theorem agrees_37 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x37 := by
  sail_decode32 (0xe4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x37)

private theorem agrees_38 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x38 := by
  sail_decode32 (0x1f86833#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x38)

private theorem agrees_39 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x39 := by
  sail_decode16 (0x822#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x39)

private theorem agrees_3a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x3a := by
  sail_decode32 (0xf4cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x3a)

private theorem agrees_3b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x3b := by
  sail_decode32 (0x1f86833#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x3b)

private theorem agrees_3c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x3c := by
  sail_decode32 (0x104c783#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x3c)

private theorem agrees_3d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x3d := by
  sail_decode16 (0x7a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x3d)

private theorem agrees_3e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x3e := by
  sail_decode32 (0x114cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x3e)

private theorem agrees_3f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x3f := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x3f)

private theorem agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x40 := by
  sail_decode16 (0x7a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x40)

private theorem agrees_41 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x41 := by
  sail_decode32 (0x124cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x41)

private theorem agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x42 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x42)

private theorem agrees_43 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x43 := by
  sail_decode16 (0x7a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x43)

private theorem agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x44 := by
  sail_decode32 (0x134cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x44)

private theorem agrees_45 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x45 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x45)

private theorem agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x46 := by
  sail_decode16 (0x7a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x46)

private theorem agrees_47 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x47 := by
  sail_decode32 (0x144cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x47)

private theorem agrees_48 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x48 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x48)

private theorem agrees_49 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x49 := by
  sail_decode16 (0x7a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x49)

private theorem agrees_4a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x4a := by
  sail_decode32 (0x154cf83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x4a)

def secp256k1publickeyDecodeStarts0 : List Nat := [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8, 0x9, 0xa, 0xb, 0xc, 0xd, 0xe, 0xf, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a]

theorem secp256k1publickeyDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ secp256k1publickeyDecodeStarts0) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_10 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_11 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_12 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_13 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_14 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_15 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_16 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_17 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_18 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_19 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_1a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_1b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_1c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_1d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_1e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_1f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_20 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_21 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_22 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_23 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_24 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_25 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_26 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_27 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_28 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_29 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_2a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_2b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_2c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_2d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_2e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_2f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_30 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_31 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_32 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_33 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_34 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_35 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_36 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_37 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_38 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_39 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_3a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_3b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_3c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_3d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_3e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_3f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_40 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_41 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_42 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_43 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_44 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_45 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_46 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_47 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_48 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_49 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_4a s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
