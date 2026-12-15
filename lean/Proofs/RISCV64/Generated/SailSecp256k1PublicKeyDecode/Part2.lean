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

private theorem agrees_96 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x96 := by
  sail_decode32 (0x3833283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x96)

private theorem agrees_97 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x97 := by
  sail_decode16 (0xec96#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x97)

private theorem agrees_98 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x98 := by
  sail_decode32 (0x3317#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x98)

private theorem agrees_99 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x99 := by
  sail_decode32 (0xb3c30313#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x99)

private theorem agrees_9a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x9a := by
  sail_decode32 (0x2833283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x9a)

private theorem agrees_9b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x9b := by
  sail_decode16 (0xf096#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x9b)

private theorem agrees_9c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x9c := by
  sail_decode32 (0x3033283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x9c)

private theorem agrees_9d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x9d := by
  sail_decode16 (0xf496#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x9d)

private theorem agrees_9e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x9e := by
  sail_decode32 (0x3833283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x9e)

private theorem agrees_9f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x9f := by
  sail_decode16 (0xf896#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x9f)

private theorem agrees_a0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xa0 := by
  sail_decode32 (0x4033283#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xa0)

private theorem agrees_a1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xa1 := by
  sail_decode16 (0xfc96#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xa1)

private theorem agrees_a2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xa2 := by
  sail_decode16 (0x110#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xa2)

private theorem agrees_a3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xa3 := by
  sail_decode16 (0x858a#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xa3)

private theorem agrees_a4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xa4 := by
  sail_decode16 (0x1008#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xa4)

private theorem agrees_a5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xa5 := by
  sail_decode32 (0x57f010ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xa5)

private theorem agrees_a6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xa6 := by
  sail_decode16 (0x108#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xa6)

private theorem agrees_a7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xa7 := by
  sail_decode16 (0x118c#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xa7)

private theorem agrees_a8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xa8 := by
  sail_decode32 (0x366020ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xa8)

private theorem agrees_a9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xa9 := by
  sail_decode16 (0x6292#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xa9)

private theorem agrees_aa (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xaa := by
  sail_decode32 (0x12f293#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xaa)

private theorem agrees_ab (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xab := by
  sail_decode32 (0x228313#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xab)

private theorem agrees_ac (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xac := by
  sail_decode32 (0x690023#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xac)

private theorem agrees_ad (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xad := by
  sail_decode16 (0x770e#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xad)

private theorem agrees_ae (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xae := by
  sail_decode16 (0x77ae#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xae)

private theorem agrees_af (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xaf := by
  sail_decode16 (0x784e#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xaf)

private theorem agrees_b0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xb0 := by
  sail_decode16 (0x78ee#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xb0)

private theorem agrees_b1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xb1 := by
  sail_decode32 (0x388df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xb1)

private theorem agrees_b2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xb2 := by
  sail_decode32 (0x1f900a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xb2)

private theorem agrees_b3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xb3 := by
  sail_decode32 (0x308df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xb3)

private theorem agrees_b4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xb4 := by
  sail_decode32 (0x1f90123#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xb4)

private theorem agrees_b5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xb5 := by
  sail_decode32 (0x288df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xb5)

private theorem agrees_b6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xb6 := by
  sail_decode32 (0x1f901a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xb6)

private theorem agrees_b7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xb7 := by
  sail_decode32 (0x208df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xb7)

private theorem agrees_b8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xb8 := by
  sail_decode32 (0x1f90223#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xb8)

private theorem agrees_b9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xb9 := by
  sail_decode32 (0x188df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xb9)

private theorem agrees_ba (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xba := by
  sail_decode32 (0x1f902a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xba)

private theorem agrees_bb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xbb := by
  sail_decode32 (0x108df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xbb)

private theorem agrees_bc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xbc := by
  sail_decode32 (0x1f90323#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xbc)

private theorem agrees_bd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xbd := by
  sail_decode32 (0x88df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xbd)

private theorem agrees_be (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xbe := by
  sail_decode32 (0x1f903a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xbe)

private theorem agrees_bf (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xbf := by
  sail_decode32 (0x8df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xbf)

private theorem agrees_c0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xc0 := by
  sail_decode32 (0x1f90423#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xc0)

private theorem agrees_c1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xc1 := by
  sail_decode32 (0x3885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xc1)

private theorem agrees_c2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xc2 := by
  sail_decode32 (0x1f904a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xc2)

private theorem agrees_c3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xc3 := by
  sail_decode32 (0x3085f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xc3)

private theorem agrees_c4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xc4 := by
  sail_decode32 (0x1f90523#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xc4)

private theorem agrees_c5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xc5 := by
  sail_decode32 (0x2885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xc5)

private theorem agrees_c6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xc6 := by
  sail_decode32 (0x1f905a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xc6)

private theorem agrees_c7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xc7 := by
  sail_decode32 (0x2085f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xc7)

private theorem agrees_c8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xc8 := by
  sail_decode32 (0x1f90623#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xc8)

private theorem agrees_c9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xc9 := by
  sail_decode32 (0x1885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xc9)

private theorem agrees_ca (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xca := by
  sail_decode32 (0x1f906a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xca)

private theorem agrees_cb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xcb := by
  sail_decode32 (0x1085f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xcb)

private theorem agrees_cc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xcc := by
  sail_decode32 (0x1f90723#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xcc)

private theorem agrees_cd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xcd := by
  sail_decode32 (0x885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xcd)

private theorem agrees_ce (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xce := by
  sail_decode32 (0x1f907a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xce)

private theorem agrees_cf (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xcf := by
  sail_decode32 (0x85f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xcf)

private theorem agrees_d0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xd0 := by
  sail_decode32 (0x1f90823#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xd0)

private theorem agrees_d1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xd1 := by
  sail_decode32 (0x387df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xd1)

private theorem agrees_d2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xd2 := by
  sail_decode32 (0x1f908a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xd2)

private theorem agrees_d3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xd3 := by
  sail_decode32 (0x307df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xd3)

private theorem agrees_d4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xd4 := by
  sail_decode32 (0x1f90923#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xd4)

private theorem agrees_d5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xd5 := by
  sail_decode32 (0x287df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xd5)

private theorem agrees_d6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xd6 := by
  sail_decode32 (0x1f909a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xd6)

private theorem agrees_d7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xd7 := by
  sail_decode32 (0x207df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xd7)

private theorem agrees_d8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xd8 := by
  sail_decode32 (0x1f90a23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xd8)

private theorem agrees_d9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xd9 := by
  sail_decode32 (0x187df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xd9)

private theorem agrees_da (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xda := by
  sail_decode32 (0x1f90aa3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xda)

private theorem agrees_db (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xdb := by
  sail_decode32 (0x107df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xdb)

private theorem agrees_dc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xdc := by
  sail_decode32 (0x1f90b23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xdc)

private theorem agrees_dd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xdd := by
  sail_decode32 (0x87df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xdd)

private theorem agrees_de (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xde := by
  sail_decode32 (0x1f90ba3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xde)

private theorem agrees_df (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xdf := by
  sail_decode32 (0x7df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xdf)

private theorem agrees_e0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xe0 := by
  sail_decode32 (0x1f90c23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xe0)

def secp256k1publickeyDecodeStarts2 : List Nat := [0x96, 0x97, 0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xbb, 0xbc, 0xbd, 0xbe, 0xbf, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7, 0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf, 0xd0, 0xd1, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7, 0xd8, 0xd9, 0xda, 0xdb, 0xdc, 0xdd, 0xde, 0xdf, 0xe0]

theorem secp256k1publickeyDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ secp256k1publickeyDecodeStarts2) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_96 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_97 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_98 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_99 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_9a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_9b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_9c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_9d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_9e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_9f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_a0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_a1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_a2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_a3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_a4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_a5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_a6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_a7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_a8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_a9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_aa s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ab s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ac s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ad s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ae s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_af s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_b0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_b1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_b2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_b3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_b4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_b5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_b6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_b7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_b8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_b9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ba s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_bb s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_bc s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_bd s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_be s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_bf s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_c0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_c1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_c2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_c3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_c4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_c5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_c6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_c7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_c8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_c9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ca s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_cb s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_cc s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_cd s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ce s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_cf s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_d0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_d1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_d2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_d3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_d4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_d5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_d6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_d7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_d8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_d9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_da s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_db s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_dc s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_dd s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_de s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_df s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_e0 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
