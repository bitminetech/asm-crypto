import Proofs.P256PublicKey.Code
import Models.P256PublicKeyImage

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

private theorem agrees_12c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x12c := by
  sail_decode32 (0x3f90ea3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x12c)

private theorem agrees_12d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x12d := by
  sail_decode32 (0x1075f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x12d)

private theorem agrees_12e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x12e := by
  sail_decode32 (0x3f90f23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x12e)

private theorem agrees_12f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x12f := by
  sail_decode32 (0x875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x12f)

private theorem agrees_130 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x130 := by
  sail_decode32 (0x3f90fa3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x130)

private theorem agrees_131 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x131 := by
  sail_decode32 (0x75f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x131)

private theorem agrees_132 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x132 := by
  sail_decode32 (0x5f90023#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x132)

private theorem agrees_133 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x133 := by
  sail_decode16 (0x4501#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x133)

private theorem agrees_134 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x134 := by
  sail_decode16 (0x7092#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x134)

private theorem agrees_135 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x135 := by
  sail_decode16 (0x7432#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x135)

private theorem agrees_136 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x136 := by
  sail_decode16 (0x74d2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x136)

private theorem agrees_137 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x137 := by
  sail_decode16 (0x7972#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x137)

private theorem agrees_138 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x138 := by
  sail_decode16 (0x6996#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x138)

private theorem agrees_139 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x139 := by
  sail_decode16 (0x6a36#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x139)

private theorem agrees_13a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x13a := by
  sail_decode16 (0x6ad6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x13a)

private theorem agrees_13b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x13b := by
  sail_decode16 (0x6b76#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x13b)

private theorem agrees_13c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x13c := by
  sail_decode16 (0x7b96#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x13c)

private theorem agrees_13d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x13d := by
  sail_decode16 (0x7c36#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x13d)

private theorem agrees_13e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x13e := by
  sail_decode16 (0x7cd6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x13e)

private theorem agrees_13f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x13f := by
  sail_decode16 (0x7d76#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x13f)

private theorem agrees_140 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x140 := by
  sail_decode16 (0x6d9a#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x140)

private theorem agrees_141 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x141 := by
  sail_decode16 (0x6159#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x141)

private theorem agrees_142 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s 0x142 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions[idx]!) 0x142)

def p256publickeyDecodeStarts4 : List Nat := [0x12c, 0x12d, 0x12e, 0x12f, 0x130, 0x131, 0x132, 0x133, 0x134, 0x135, 0x136, 0x137, 0x138, 0x139, 0x13a, 0x13b, 0x13c, 0x13d, 0x13e, 0x13f, 0x140, 0x141, 0x142]

theorem p256publickeyDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ p256publickeyDecodeStarts4) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_12c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_12d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_12e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_12f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_130 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_131 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_132 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_133 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_134 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_135 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_136 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_137 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_138 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_139 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_13a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_13b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_13c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_13d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_13e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_13f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_140 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_141 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s) (agrees_142 s profile) (
      (by simp))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
