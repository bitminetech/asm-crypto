import Proofs.P256ECDH.Code
import Models.P256SignImage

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

private theorem agrees_339 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x339 := by
  sail_decode32 (0x3f98fa3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x339)

private theorem agrees_33a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x33a := by
  sail_decode32 (0x1498863#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x33a)

private theorem agrees_33b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x33b := by
  sail_decode16 (0x89d2#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x33b)

private theorem agrees_33c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x33c := by
  sail_decode16 (0x770a#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x33c)

private theorem agrees_33d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x33d := by
  sail_decode16 (0x77aa#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x33d)

private theorem agrees_33e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x33e := by
  sail_decode16 (0x784a#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x33e)

private theorem agrees_33f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x33f := by
  sail_decode16 (0x78ea#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x33f)

private theorem agrees_340 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x340 := by
  sail_decode16 (0xbdcd#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x340)

private theorem agrees_341 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x341 := by
  sail_decode16 (0x4501#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x341)

private theorem agrees_342 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x342 := by
  sail_decode32 (0x3f013083#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x342)

private theorem agrees_343 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x343 := by
  sail_decode32 (0x3f813403#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x343)

private theorem agrees_344 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x344 := by
  sail_decode32 (0x40013483#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x344)

private theorem agrees_345 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x345 := by
  sail_decode32 (0x40813903#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x345)

private theorem agrees_346 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x346 := by
  sail_decode32 (0x41013983#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x346)

private theorem agrees_347 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x347 := by
  sail_decode32 (0x41813a03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x347)

private theorem agrees_348 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x348 := by
  sail_decode32 (0x42013a83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x348)

private theorem agrees_349 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x349 := by
  sail_decode32 (0x42813b03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x349)

private theorem agrees_34a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x34a := by
  sail_decode32 (0x43013b83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x34a)

private theorem agrees_34b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x34b := by
  sail_decode32 (0x43813c03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x34b)

private theorem agrees_34c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x34c := by
  sail_decode32 (0x44013c83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x34c)

private theorem agrees_34d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x34d := by
  sail_decode32 (0x44813d03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x34d)

private theorem agrees_34e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x34e := by
  sail_decode32 (0x45013d83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x34e)

private theorem agrees_34f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x34f := by
  sail_decode32 (0x46010113#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x34f)

private theorem agrees_350 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x350 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x350)

def p256signDecodeStarts11 : List Nat := [0x339, 0x33a, 0x33b, 0x33c, 0x33d, 0x33e, 0x33f, 0x340, 0x341, 0x342, 0x343, 0x344, 0x345, 0x346, 0x347, 0x348, 0x349, 0x34a, 0x34b, 0x34c, 0x34d, 0x34e, 0x34f, 0x350]

theorem p256signDecodePart11 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ p256signDecodeStarts11) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_339 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_33a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_33b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_33c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_33d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_33e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_33f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_340 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_341 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_342 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_343 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_344 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_345 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_346 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_347 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_348 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_349 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_34a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_34b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_34c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_34d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_34e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_34f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_350 s profile) (
      (by simp)))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
