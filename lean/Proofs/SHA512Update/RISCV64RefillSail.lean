import Proofs.SHA512Update.RISCV64Front

namespace Crypto.SHA512Update.RISCV64
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (decodeChunk)

theorem refillCompare_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < refillCompareImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk refillCompareImage s i := by
  have size : refillCompareImage.length = 3 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · sail_decode32 (0x08000313#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk refillCompareImage[j]!) 0)
  · sail_decode32 (0x41330333#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk refillCompareImage[j]!) 1)
  · sail_decode32 (0x00697363#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk refillCompareImage[j]!) 2)

theorem refillSelect_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < refillSelectImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk refillSelectImage s i := by
  have size : refillSelectImage.length = 1 := by decide
  rw [size] at index
  have eq : i = 0 := by omega
  subst i
  sail_decode16 (0x834a#16) in s under profile as polyInstruction
    agrees ((fun j => decodeChunk refillSelectImage[j]!) 0)

theorem refillArgs_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < refillArgsImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk refillArgsImage s i := by
  have size : refillArgsImage.length = 4 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · sail_decode32 (0x04840393#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk refillArgsImage[j]!) 0)
  · sail_decode16 (0x93ce#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk refillArgsImage[j]!) 1)
  · sail_decode16 (0x999a#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk refillArgsImage[j]!) 2)
  · sail_decode32 (0x40690933#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk refillArgsImage[j]!) 3)

end Crypto.SHA512Update.RISCV64
