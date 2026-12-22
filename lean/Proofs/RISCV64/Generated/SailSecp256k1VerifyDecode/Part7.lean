import Proofs.Secp256k1ECDH.Code
import Models.Secp256k1VerifyImage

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

private theorem agrees_20d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x20d := by
  sail_decode32 (0x1186833#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x20d)

private theorem agrees_20e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x20e := by
  sail_decode32 (0x1076733#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x20e)

private theorem agrees_20f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x20f := by
  sail_decode32 (0x173a93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x20f)

private theorem agrees_210 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x210 := by
  sail_decode32 (0x15a3023#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x210)

private theorem agrees_211 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x211 := by
  sail_decode16 (0x4501#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x211)

private theorem agrees_212 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x212 := by
  sail_decode32 (0x34013083#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x212)

private theorem agrees_213 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x213 := by
  sail_decode32 (0x34813403#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x213)

private theorem agrees_214 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x214 := by
  sail_decode32 (0x35013483#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x214)

private theorem agrees_215 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x215 := by
  sail_decode32 (0x35813903#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x215)

private theorem agrees_216 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x216 := by
  sail_decode32 (0x36013983#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x216)

private theorem agrees_217 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x217 := by
  sail_decode32 (0x36813a03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x217)

private theorem agrees_218 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x218 := by
  sail_decode32 (0x37013a83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x218)

private theorem agrees_219 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x219 := by
  sail_decode32 (0x37813b03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x219)

private theorem agrees_21a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x21a := by
  sail_decode32 (0x38013b83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x21a)

private theorem agrees_21b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x21b := by
  sail_decode32 (0x38813c03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x21b)

private theorem agrees_21c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x21c := by
  sail_decode32 (0x39013c83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x21c)

private theorem agrees_21d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x21d := by
  sail_decode32 (0x39813d03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x21d)

private theorem agrees_21e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x21e := by
  sail_decode32 (0x3a013d83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x21e)

private theorem agrees_21f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x21f := by
  sail_decode32 (0x3b010113#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x21f)

private theorem agrees_220 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s 0x220 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions[idx]!) 0x220)

def secp256k1verifyDecodeStarts7 : List Nat := [0x20d, 0x20e, 0x20f, 0x210, 0x211, 0x212, 0x213, 0x214, 0x215, 0x216, 0x217, 0x218, 0x219, 0x21a, 0x21b, 0x21c, 0x21d, 0x21e, 0x21f, 0x220]

theorem secp256k1verifyDecodePart7 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ secp256k1verifyDecodeStarts7) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_20d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_20e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_20f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_210 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_211 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_212 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_213 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_214 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_215 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_216 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_217 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_218 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_219 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_21a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_21b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_21c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_21d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_21e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_21f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.VerifyImage.RISCV64.instructions) s) (agrees_220 s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
