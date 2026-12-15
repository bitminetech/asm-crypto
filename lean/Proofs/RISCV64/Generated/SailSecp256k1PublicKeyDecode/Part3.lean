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

private theorem agrees_e1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xe1 := by
  sail_decode32 (0x3875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xe1)

private theorem agrees_e2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xe2 := by
  sail_decode32 (0x1f90ca3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xe2)

private theorem agrees_e3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xe3 := by
  sail_decode32 (0x3075f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xe3)

private theorem agrees_e4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xe4 := by
  sail_decode32 (0x1f90d23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xe4)

private theorem agrees_e5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xe5 := by
  sail_decode32 (0x2875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xe5)

private theorem agrees_e6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xe6 := by
  sail_decode32 (0x1f90da3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xe6)

private theorem agrees_e7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xe7 := by
  sail_decode32 (0x2075f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xe7)

private theorem agrees_e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xe8 := by
  sail_decode32 (0x1f90e23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xe8)

private theorem agrees_e9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xe9 := by
  sail_decode32 (0x1875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xe9)

private theorem agrees_ea (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xea := by
  sail_decode32 (0x1f90ea3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xea)

private theorem agrees_eb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xeb := by
  sail_decode32 (0x1075f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xeb)

private theorem agrees_ec (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xec := by
  sail_decode32 (0x1f90f23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xec)

private theorem agrees_ed (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xed := by
  sail_decode32 (0x875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xed)

private theorem agrees_ee (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xee := by
  sail_decode32 (0x1f90fa3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xee)

private theorem agrees_ef (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xef := by
  sail_decode32 (0x75f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xef)

private theorem agrees_f0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xf0 := by
  sail_decode32 (0x3f90023#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xf0)

private theorem agrees_f1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xf1 := by
  sail_decode16 (0x4501#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xf1)

private theorem agrees_f2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xf2 := by
  sail_decode16 (0x7092#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xf2)

private theorem agrees_f3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xf3 := by
  sail_decode16 (0x7432#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xf3)

private theorem agrees_f4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xf4 := by
  sail_decode16 (0x74d2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xf4)

private theorem agrees_f5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xf5 := by
  sail_decode16 (0x7972#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xf5)

private theorem agrees_f6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xf6 := by
  sail_decode16 (0x6996#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xf6)

private theorem agrees_f7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xf7 := by
  sail_decode16 (0x6a36#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xf7)

private theorem agrees_f8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xf8 := by
  sail_decode16 (0x6ad6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xf8)

private theorem agrees_f9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xf9 := by
  sail_decode16 (0x6b76#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xf9)

private theorem agrees_fa (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xfa := by
  sail_decode16 (0x7b96#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xfa)

private theorem agrees_fb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xfb := by
  sail_decode16 (0x7c36#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xfb)

private theorem agrees_fc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xfc := by
  sail_decode16 (0x7cd6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xfc)

private theorem agrees_fd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xfd := by
  sail_decode16 (0x7d76#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xfd)

private theorem agrees_fe (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xfe := by
  sail_decode16 (0x6d9a#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xfe)

private theorem agrees_ff (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0xff := by
  sail_decode16 (0x6159#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0xff)

private theorem agrees_100 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s 0x100 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions[idx]!) 0x100)

def secp256k1publickeyDecodeStarts3 : List Nat := [0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xeb, 0xec, 0xed, 0xee, 0xef, 0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9, 0xfa, 0xfb, 0xfc, 0xfd, 0xfe, 0xff, 0x100]

theorem secp256k1publickeyDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ secp256k1publickeyDecodeStarts3) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_e1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_e2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_e3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_e4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_e5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_e6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_e7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_e8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_e9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ea s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_eb s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ec s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ed s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ee s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ef s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_f0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_f1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_f2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_f3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_f4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_f5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_f6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_f7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_f8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_f9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_fa s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_fb s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_fc s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_fd s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_fe s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_ff s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s) (agrees_100 s profile) (
      (by simp)))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
