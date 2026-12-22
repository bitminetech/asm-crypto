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

private theorem agrees_2ee (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2ee := by
  sail_decode32 (0x1e74733#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2ee)

private theorem agrees_2ef (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2ef := by
  sail_decode32 (0xf34f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2ef)

private theorem agrees_2f0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2f0 := by
  sail_decode32 (0x1df7f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2f0)

private theorem agrees_2f1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2f1 := by
  sail_decode32 (0x1e7c7b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2f1)

private theorem agrees_2f2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2f2 := by
  sail_decode32 (0x103cf33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2f2)

private theorem agrees_2f3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2f3 := by
  sail_decode32 (0x1df7f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2f3)

private theorem agrees_2f4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2f4 := by
  sail_decode32 (0x1e84833#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2f4)

private theorem agrees_2f5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2f5 := by
  sail_decode32 (0x11e4f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2f5)

private theorem agrees_2f6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2f6 := by
  sail_decode32 (0x1df7f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2f6)

private theorem agrees_2f7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2f7 := by
  sail_decode32 (0x1e8c8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2f7)

private theorem agrees_2f8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2f8 := by
  sail_decode16 (0x8a4e#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2f8)

private theorem agrees_2f9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2f9 := by
  sail_decode16 (0x1981#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2f9)

private theorem agrees_2fa (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2fa := by
  sail_decode32 (0x388df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2fa)

private theorem agrees_2fb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2fb := by
  sail_decode32 (0x3f98023#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2fb)

private theorem agrees_2fc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2fc := by
  sail_decode32 (0x308df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2fc)

private theorem agrees_2fd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2fd := by
  sail_decode32 (0x3f980a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2fd)

private theorem agrees_2fe (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2fe := by
  sail_decode32 (0x288df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2fe)

private theorem agrees_2ff (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x2ff := by
  sail_decode32 (0x3f98123#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x2ff)

private theorem agrees_300 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x300 := by
  sail_decode32 (0x208df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x300)

private theorem agrees_301 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x301 := by
  sail_decode32 (0x3f981a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x301)

private theorem agrees_302 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x302 := by
  sail_decode32 (0x188df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x302)

private theorem agrees_303 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x303 := by
  sail_decode32 (0x3f98223#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x303)

private theorem agrees_304 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x304 := by
  sail_decode32 (0x108df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x304)

private theorem agrees_305 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x305 := by
  sail_decode32 (0x3f982a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x305)

private theorem agrees_306 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x306 := by
  sail_decode32 (0x88df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x306)

private theorem agrees_307 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x307 := by
  sail_decode32 (0x3f98323#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x307)

private theorem agrees_308 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x308 := by
  sail_decode32 (0x8df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x308)

private theorem agrees_309 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x309 := by
  sail_decode32 (0x3f983a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x309)

private theorem agrees_30a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x30a := by
  sail_decode32 (0x3885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x30a)

private theorem agrees_30b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x30b := by
  sail_decode32 (0x3f98423#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x30b)

private theorem agrees_30c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x30c := by
  sail_decode32 (0x3085f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x30c)

private theorem agrees_30d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x30d := by
  sail_decode32 (0x3f984a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x30d)

private theorem agrees_30e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x30e := by
  sail_decode32 (0x2885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x30e)

private theorem agrees_30f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x30f := by
  sail_decode32 (0x3f98523#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x30f)

private theorem agrees_310 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x310 := by
  sail_decode32 (0x2085f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x310)

private theorem agrees_311 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x311 := by
  sail_decode32 (0x3f985a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x311)

private theorem agrees_312 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x312 := by
  sail_decode32 (0x1885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x312)

private theorem agrees_313 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x313 := by
  sail_decode32 (0x3f98623#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x313)

private theorem agrees_314 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x314 := by
  sail_decode32 (0x1085f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x314)

private theorem agrees_315 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x315 := by
  sail_decode32 (0x3f986a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x315)

private theorem agrees_316 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x316 := by
  sail_decode32 (0x885f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x316)

private theorem agrees_317 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x317 := by
  sail_decode32 (0x3f98723#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x317)

private theorem agrees_318 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x318 := by
  sail_decode32 (0x85f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x318)

private theorem agrees_319 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x319 := by
  sail_decode32 (0x3f987a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x319)

private theorem agrees_31a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x31a := by
  sail_decode32 (0x387df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x31a)

private theorem agrees_31b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x31b := by
  sail_decode32 (0x3f98823#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x31b)

private theorem agrees_31c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x31c := by
  sail_decode32 (0x307df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x31c)

private theorem agrees_31d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x31d := by
  sail_decode32 (0x3f988a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x31d)

private theorem agrees_31e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x31e := by
  sail_decode32 (0x287df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x31e)

private theorem agrees_31f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x31f := by
  sail_decode32 (0x3f98923#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x31f)

private theorem agrees_320 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x320 := by
  sail_decode32 (0x207df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x320)

private theorem agrees_321 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x321 := by
  sail_decode32 (0x3f989a3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x321)

private theorem agrees_322 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x322 := by
  sail_decode32 (0x187df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x322)

private theorem agrees_323 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x323 := by
  sail_decode32 (0x3f98a23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x323)

private theorem agrees_324 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x324 := by
  sail_decode32 (0x107df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x324)

private theorem agrees_325 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x325 := by
  sail_decode32 (0x3f98aa3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x325)

private theorem agrees_326 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x326 := by
  sail_decode32 (0x87df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x326)

private theorem agrees_327 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x327 := by
  sail_decode32 (0x3f98b23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x327)

private theorem agrees_328 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x328 := by
  sail_decode32 (0x7df93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x328)

private theorem agrees_329 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x329 := by
  sail_decode32 (0x3f98ba3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x329)

private theorem agrees_32a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x32a := by
  sail_decode32 (0x3875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x32a)

private theorem agrees_32b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x32b := by
  sail_decode32 (0x3f98c23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x32b)

private theorem agrees_32c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x32c := by
  sail_decode32 (0x3075f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x32c)

private theorem agrees_32d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x32d := by
  sail_decode32 (0x3f98ca3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x32d)

private theorem agrees_32e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x32e := by
  sail_decode32 (0x2875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x32e)

private theorem agrees_32f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x32f := by
  sail_decode32 (0x3f98d23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x32f)

private theorem agrees_330 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x330 := by
  sail_decode32 (0x2075f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x330)

private theorem agrees_331 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x331 := by
  sail_decode32 (0x3f98da3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x331)

private theorem agrees_332 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x332 := by
  sail_decode32 (0x1875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x332)

private theorem agrees_333 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x333 := by
  sail_decode32 (0x3f98e23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x333)

private theorem agrees_334 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x334 := by
  sail_decode32 (0x1075f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x334)

private theorem agrees_335 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x335 := by
  sail_decode32 (0x3f98ea3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x335)

private theorem agrees_336 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x336 := by
  sail_decode32 (0x875f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x336)

private theorem agrees_337 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x337 := by
  sail_decode32 (0x3f98f23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x337)

private theorem agrees_338 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s 0x338 := by
  sail_decode32 (0x75f93#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions[idx]!) 0x338)

def p256signDecodeStarts10 : List Nat := [0x2ee, 0x2ef, 0x2f0, 0x2f1, 0x2f2, 0x2f3, 0x2f4, 0x2f5, 0x2f6, 0x2f7, 0x2f8, 0x2f9, 0x2fa, 0x2fb, 0x2fc, 0x2fd, 0x2fe, 0x2ff, 0x300, 0x301, 0x302, 0x303, 0x304, 0x305, 0x306, 0x307, 0x308, 0x309, 0x30a, 0x30b, 0x30c, 0x30d, 0x30e, 0x30f, 0x310, 0x311, 0x312, 0x313, 0x314, 0x315, 0x316, 0x317, 0x318, 0x319, 0x31a, 0x31b, 0x31c, 0x31d, 0x31e, 0x31f, 0x320, 0x321, 0x322, 0x323, 0x324, 0x325, 0x326, 0x327, 0x328, 0x329, 0x32a, 0x32b, 0x32c, 0x32d, 0x32e, 0x32f, 0x330, 0x331, 0x332, 0x333, 0x334, 0x335, 0x336, 0x337, 0x338]

theorem p256signDecodePart10 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ p256signDecodeStarts10) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2ee s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2ef s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2f0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2f1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2f2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2f3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2f4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2f5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2f6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2f7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2f8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2f9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2fa s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2fb s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2fc s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2fd s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2fe s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_2ff s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_300 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_301 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_302 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_303 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_304 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_305 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_306 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_307 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_308 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_309 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_30a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_30b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_30c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_30d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_30e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_30f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_310 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_311 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_312 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_313 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_314 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_315 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_316 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_317 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_318 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_319 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_31a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_31b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_31c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_31d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_31e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_31f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_320 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_321 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_322 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_323 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_324 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_325 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_326 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_327 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_328 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_329 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_32a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_32b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_32c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_32d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_32e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_32f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_330 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_331 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_332 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_333 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_334 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_335 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_336 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_337 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.SignImage.RISCV64.instructions) s) (agrees_338 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
