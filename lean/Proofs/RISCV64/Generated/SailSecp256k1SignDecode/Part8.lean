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

private theorem agrees_258 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x258 := by
  sail_decode32 (0x2e013883#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x258)

private theorem agrees_259 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x259 := by
  sail_decode32 (0xcbf03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x259)

private theorem agrees_25a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x25a := by
  sail_decode32 (0x1e73eb3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x25a)

private theorem agrees_25b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x25b := by
  sail_decode32 (0x41e702b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x25b)

private theorem agrees_25c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x25c := by
  sail_decode32 (0x8cbf03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x25c)

private theorem agrees_25d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x25d := by
  sail_decode32 (0x1e7bfb3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x25d)

private theorem agrees_25e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x25e := by
  sail_decode32 (0x41e78333#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x25e)

private theorem agrees_25f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x25f := by
  sail_decode32 (0x1d33f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x25f)

private theorem agrees_260 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x260 := by
  sail_decode32 (0x41d30333#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x260)

private theorem agrees_261 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x261 := by
  sail_decode32 (0x1efeeb3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x261)

private theorem agrees_262 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x262 := by
  sail_decode32 (0x10cbf03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x262)

private theorem agrees_263 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x263 := by
  sail_decode32 (0x1e83fb3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x263)

private theorem agrees_264 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x264 := by
  sail_decode32 (0x41e803b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x264)

private theorem agrees_265 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x265 := by
  sail_decode32 (0x1d3bf33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x265)

private theorem agrees_266 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x266 := by
  sail_decode32 (0x41d383b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x266)

private theorem agrees_267 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x267 := by
  sail_decode32 (0x1efeeb3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x267)

private theorem agrees_268 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x268 := by
  sail_decode32 (0x18cbf03#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x268)

private theorem agrees_269 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x269 := by
  sail_decode32 (0x1e8bfb3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x269)

private theorem agrees_26a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x26a := by
  sail_decode32 (0x41e88e33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x26a)

private theorem agrees_26b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x26b := by
  sail_decode32 (0x1de3f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x26b)

private theorem agrees_26c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x26c := by
  sail_decode32 (0x41de0e33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x26c)

private theorem agrees_26d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x26d := by
  sail_decode32 (0x1efeeb3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x26d)

private theorem agrees_26e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x26e := by
  sail_decode16 (0x1efd#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x26e)

private theorem agrees_26f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x26f := by
  sail_decode32 (0xe2cf33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x26f)

private theorem agrees_270 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x270 := by
  sail_decode32 (0x1df7f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x270)

private theorem agrees_271 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x271 := by
  sail_decode32 (0x1e74733#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x271)

private theorem agrees_272 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x272 := by
  sail_decode32 (0xf34f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x272)

private theorem agrees_273 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x273 := by
  sail_decode32 (0x1df7f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x273)

private theorem agrees_274 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x274 := by
  sail_decode32 (0x1e7c7b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x274)

private theorem agrees_275 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x275 := by
  sail_decode32 (0x103cf33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x275)

private theorem agrees_276 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x276 := by
  sail_decode32 (0x1df7f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x276)

private theorem agrees_277 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x277 := by
  sail_decode32 (0x1e84833#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x277)

private theorem agrees_278 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x278 := by
  sail_decode32 (0x11e4f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x278)

private theorem agrees_279 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x279 := by
  sail_decode32 (0x1df7f33#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x279)

private theorem agrees_27a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x27a := by
  sail_decode32 (0x1e8c8b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x27a)

private theorem agrees_27b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x27b := by
  sail_decode32 (0xf76533#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x27b)

private theorem agrees_27c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x27c := by
  sail_decode32 (0x1056533#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x27c)

private theorem agrees_27d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x27d := by
  sail_decode32 (0x1156533#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x27d)

private theorem agrees_27e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x27e := by
  sail_decode32 (0xa03bb3#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x27e)

private theorem agrees_27f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x27f := by
  sail_decode32 (0x30e13423#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x27f)

private theorem agrees_280 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x280 := by
  sail_decode32 (0x30f13823#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x280)

private theorem agrees_281 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x281 := by
  sail_decode32 (0x31013c23#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x281)

private theorem agrees_282 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x282 := by
  sail_decode32 (0x33113023#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x282)

private theorem agrees_283 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x283 := by
  sail_decode16 (0x628#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x283)

private theorem agrees_284 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x284 := by
  sail_decode16 (0x7ac#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x284)

private theorem agrees_285 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x285 := by
  sail_decode16 (0x8666#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x285)

private theorem agrees_286 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x286 := by
  sail_decode16 (0x6b4#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x286)

private theorem agrees_287 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x287 := by
  sail_decode32 (0x550010ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x287)

private theorem agrees_288 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x288 := by
  sail_decode16 (0x1328#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x288)

private theorem agrees_289 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x289 := by
  sail_decode16 (0x7ac#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x289)

private theorem agrees_28a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x28a := by
  sail_decode16 (0x8666#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x28a)

private theorem agrees_28b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x28b := by
  sail_decode16 (0x16b4#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x28b)

private theorem agrees_28c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x28c := by
  sail_decode32 (0x544010ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x28c)

private theorem agrees_28d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x28d := by
  sail_decode16 (0x6a8#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x28d)

private theorem agrees_28e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x28e := by
  sail_decode16 (0x16ac#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x28e)

private theorem agrees_28f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x28f := by
  sail_decode16 (0x8666#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x28f)

private theorem agrees_290 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x290 := by
  sail_decode16 (0x734#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x290)

private theorem agrees_291 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x291 := by
  sail_decode32 (0x538010ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x291)

private theorem agrees_292 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x292 := by
  sail_decode16 (0x3a8#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x292)

private theorem agrees_293 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x293 := by
  sail_decode16 (0x7ac#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x293)

private theorem agrees_294 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x294 := by
  sail_decode16 (0x8666#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x294)

private theorem agrees_295 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x295 := by
  sail_decode16 (0x16b4#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x295)

private theorem agrees_296 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x296 := by
  sail_decode32 (0x52c010ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x296)

private theorem agrees_297 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x297 := by
  sail_decode16 (0x728#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x297)

private theorem agrees_298 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x298 := by
  sail_decode16 (0x16ac#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x298)

private theorem agrees_299 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x299 := by
  sail_decode16 (0x8666#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x299)

private theorem agrees_29a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x29a := by
  sail_decode16 (0x1634#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x29a)

private theorem agrees_29b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x29b := by
  sail_decode32 (0x1b1010ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x29b)

private theorem agrees_29c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x29c := by
  sail_decode16 (0x13a8#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x29c)

private theorem agrees_29d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x29d := by
  sail_decode16 (0x7ac#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x29d)

private theorem agrees_29e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x29e := by
  sail_decode16 (0x8666#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x29e)

private theorem agrees_29f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x29f := by
  sail_decode16 (0x16b4#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x29f)

private theorem agrees_2a0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x2a0 := by
  sail_decode32 (0x514010ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x2a0)

private theorem agrees_2a1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x2a1 := by
  sail_decode16 (0x16a8#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x2a1)

private theorem agrees_2a2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s 0x2a2 := by
  sail_decode32 (0x2597#32) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions[idx]!) 0x2a2)

def secp256k1signDecodeStarts8 : List Nat := [0x258, 0x259, 0x25a, 0x25b, 0x25c, 0x25d, 0x25e, 0x25f, 0x260, 0x261, 0x262, 0x263, 0x264, 0x265, 0x266, 0x267, 0x268, 0x269, 0x26a, 0x26b, 0x26c, 0x26d, 0x26e, 0x26f, 0x270, 0x271, 0x272, 0x273, 0x274, 0x275, 0x276, 0x277, 0x278, 0x279, 0x27a, 0x27b, 0x27c, 0x27d, 0x27e, 0x27f, 0x280, 0x281, 0x282, 0x283, 0x284, 0x285, 0x286, 0x287, 0x288, 0x289, 0x28a, 0x28b, 0x28c, 0x28d, 0x28e, 0x28f, 0x290, 0x291, 0x292, 0x293, 0x294, 0x295, 0x296, 0x297, 0x298, 0x299, 0x29a, 0x29b, 0x29c, 0x29d, 0x29e, 0x29f, 0x2a0, 0x2a1, 0x2a2]

theorem secp256k1signDecodePart8 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ secp256k1signDecodeStarts8) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_258 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_259 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_25a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_25b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_25c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_25d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_25e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_25f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_260 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_261 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_262 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_263 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_264 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_265 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_266 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_267 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_268 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_269 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_26a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_26b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_26c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_26d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_26e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_26f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_270 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_271 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_272 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_273 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_274 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_275 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_276 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_277 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_278 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_279 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_27a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_27b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_27c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_27d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_27e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_27f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_280 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_281 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_282 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_283 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_284 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_285 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_286 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_287 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_288 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_289 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_28a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_28b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_28c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_28d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_28e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_28f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_290 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_291 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_292 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_293 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_294 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_295 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_296 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_297 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_298 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_299 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_29a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_29b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_29c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_29d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_29e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_29f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_2a0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_2a1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.SignImage.RISCV64.instructions) s) (agrees_2a2 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
