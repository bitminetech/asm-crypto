import Proofs.Secp256k1ECDH.Code
import Models.Secp256k1SignImage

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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x339 := by
  sail_decode32 (0x68c8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x339)

private theorem agrees_33a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x33a := by
  sail_decode32 (0x58f8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x33a)

private theorem agrees_33b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x33b := by
  sail_decode32 (0x68c8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x33b)

private theorem agrees_33c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x33c := by
  sail_decode32 (0x388df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x33c)

private theorem agrees_33d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x33d := by
  sail_decode32 (0x3f98023#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x33d)

private theorem agrees_33e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x33e := by
  sail_decode32 (0x308df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x33e)

private theorem agrees_33f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x33f := by
  sail_decode32 (0x3f980a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x33f)

private theorem agrees_340 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x340 := by
  sail_decode32 (0x288df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x340)

private theorem agrees_341 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x341 := by
  sail_decode32 (0x3f98123#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x341)

private theorem agrees_342 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x342 := by
  sail_decode32 (0x208df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x342)

private theorem agrees_343 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x343 := by
  sail_decode32 (0x3f981a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x343)

private theorem agrees_344 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x344 := by
  sail_decode32 (0x188df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x344)

private theorem agrees_345 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x345 := by
  sail_decode32 (0x3f98223#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x345)

private theorem agrees_346 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x346 := by
  sail_decode32 (0x108df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x346)

private theorem agrees_347 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x347 := by
  sail_decode32 (0x3f982a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x347)

private theorem agrees_348 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x348 := by
  sail_decode32 (0x88df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x348)

private theorem agrees_349 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x349 := by
  sail_decode32 (0x3f98323#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x349)

private theorem agrees_34a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x34a := by
  sail_decode32 (0x8df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x34a)

private theorem agrees_34b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x34b := by
  sail_decode32 (0x3f983a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x34b)

private theorem agrees_34c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x34c := by
  sail_decode32 (0x3885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x34c)

private theorem agrees_34d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x34d := by
  sail_decode32 (0x3f98423#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x34d)

private theorem agrees_34e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x34e := by
  sail_decode32 (0x3085f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x34e)

private theorem agrees_34f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x34f := by
  sail_decode32 (0x3f984a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x34f)

private theorem agrees_350 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x350 := by
  sail_decode32 (0x2885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x350)

private theorem agrees_351 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x351 := by
  sail_decode32 (0x3f98523#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x351)

private theorem agrees_352 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x352 := by
  sail_decode32 (0x2085f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x352)

private theorem agrees_353 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x353 := by
  sail_decode32 (0x3f985a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x353)

private theorem agrees_354 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x354 := by
  sail_decode32 (0x1885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x354)

private theorem agrees_355 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x355 := by
  sail_decode32 (0x3f98623#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x355)

private theorem agrees_356 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x356 := by
  sail_decode32 (0x1085f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x356)

private theorem agrees_357 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x357 := by
  sail_decode32 (0x3f986a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x357)

private theorem agrees_358 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x358 := by
  sail_decode32 (0x885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x358)

private theorem agrees_359 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x359 := by
  sail_decode32 (0x3f98723#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x359)

private theorem agrees_35a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x35a := by
  sail_decode32 (0x85f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x35a)

private theorem agrees_35b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x35b := by
  sail_decode32 (0x3f987a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x35b)

private theorem agrees_35c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x35c := by
  sail_decode32 (0x387df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x35c)

private theorem agrees_35d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x35d := by
  sail_decode32 (0x3f98823#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x35d)

private theorem agrees_35e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x35e := by
  sail_decode32 (0x307df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x35e)

private theorem agrees_35f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x35f := by
  sail_decode32 (0x3f988a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x35f)

private theorem agrees_360 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x360 := by
  sail_decode32 (0x287df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x360)

private theorem agrees_361 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x361 := by
  sail_decode32 (0x3f98923#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x361)

private theorem agrees_362 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x362 := by
  sail_decode32 (0x207df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x362)

private theorem agrees_363 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x363 := by
  sail_decode32 (0x3f989a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x363)

private theorem agrees_364 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x364 := by
  sail_decode32 (0x187df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x364)

private theorem agrees_365 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x365 := by
  sail_decode32 (0x3f98a23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x365)

private theorem agrees_366 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x366 := by
  sail_decode32 (0x107df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x366)

private theorem agrees_367 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x367 := by
  sail_decode32 (0x3f98aa3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x367)

private theorem agrees_368 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x368 := by
  sail_decode32 (0x87df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x368)

private theorem agrees_369 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x369 := by
  sail_decode32 (0x3f98b23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x369)

private theorem agrees_36a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x36a := by
  sail_decode32 (0x7df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x36a)

private theorem agrees_36b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x36b := by
  sail_decode32 (0x3f98ba3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x36b)

private theorem agrees_36c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x36c := by
  sail_decode32 (0x3875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x36c)

private theorem agrees_36d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x36d := by
  sail_decode32 (0x3f98c23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x36d)

private theorem agrees_36e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x36e := by
  sail_decode32 (0x3075f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x36e)

private theorem agrees_36f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x36f := by
  sail_decode32 (0x3f98ca3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x36f)

private theorem agrees_370 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x370 := by
  sail_decode32 (0x2875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x370)

private theorem agrees_371 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x371 := by
  sail_decode32 (0x3f98d23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x371)

private theorem agrees_372 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x372 := by
  sail_decode32 (0x2075f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x372)

private theorem agrees_373 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x373 := by
  sail_decode32 (0x3f98da3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x373)

private theorem agrees_374 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x374 := by
  sail_decode32 (0x1875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x374)

private theorem agrees_375 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x375 := by
  sail_decode32 (0x3f98e23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x375)

private theorem agrees_376 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x376 := by
  sail_decode32 (0x1075f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x376)

private theorem agrees_377 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x377 := by
  sail_decode32 (0x3f98ea3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x377)

private theorem agrees_378 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x378 := by
  sail_decode32 (0x875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x378)

private theorem agrees_379 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x379 := by
  sail_decode32 (0x3f98f23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x379)

private theorem agrees_37a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x37a := by
  sail_decode32 (0x75f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x37a)

private theorem agrees_37b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x37b := by
  sail_decode32 (0x3f98fa3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x37b)

private theorem agrees_37c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x37c := by
  sail_decode16 (0x4501#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x37c)

private theorem agrees_37d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x37d := by
  sail_decode32 (0x3f013083#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x37d)

private theorem agrees_37e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x37e := by
  sail_decode32 (0x3f813403#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x37e)

private theorem agrees_37f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x37f := by
  sail_decode32 (0x40013483#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x37f)

private theorem agrees_380 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x380 := by
  sail_decode32 (0x40813903#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x380)

private theorem agrees_381 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x381 := by
  sail_decode32 (0x41013983#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x381)

private theorem agrees_382 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x382 := by
  sail_decode32 (0x41813a03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x382)

private theorem agrees_383 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x383 := by
  sail_decode32 (0x42013a83#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x383)

def secp256k1signDecodeStarts11 : List Nat := [0x339, 0x33a, 0x33b, 0x33c, 0x33d, 0x33e, 0x33f, 0x340, 0x341, 0x342, 0x343, 0x344, 0x345, 0x346, 0x347, 0x348, 0x349, 0x34a, 0x34b, 0x34c, 0x34d, 0x34e, 0x34f, 0x350, 0x351, 0x352, 0x353, 0x354, 0x355, 0x356, 0x357, 0x358, 0x359, 0x35a, 0x35b, 0x35c, 0x35d, 0x35e, 0x35f, 0x360, 0x361, 0x362, 0x363, 0x364, 0x365, 0x366, 0x367, 0x368, 0x369, 0x36a, 0x36b, 0x36c, 0x36d, 0x36e, 0x36f, 0x370, 0x371, 0x372, 0x373, 0x374, 0x375, 0x376, 0x377, 0x378, 0x379, 0x37a, 0x37b, 0x37c, 0x37d, 0x37e, 0x37f, 0x380, 0x381, 0x382, 0x383]

theorem secp256k1signDecodePart11 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ secp256k1signDecodeStarts11) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_339 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_33a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_33b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_33c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_33d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_33e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_33f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_340 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_341 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_342 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_343 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_344 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_345 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_346 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_347 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_348 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_349 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_34a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_34b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_34c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_34d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_34e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_34f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_350 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_351 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_352 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_353 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_354 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_355 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_356 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_357 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_358 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_359 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_35a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_35b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_35c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_35d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_35e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_35f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_360 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_361 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_362 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_363 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_364 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_365 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_366 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_367 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_368 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_369 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_36a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_36b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_36c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_36d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_36e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_36f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_370 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_371 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_372 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_373 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_374 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_375 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_376 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_377 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_378 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_379 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_37a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_37b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_37c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_37d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_37e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_37f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_380 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_381 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_382 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_383 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
