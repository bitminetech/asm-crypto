import Proofs.SHA512Update.RISCV64Unaligned

namespace Crypto.SHA512Update.RISCV64
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (decodeChunk)

theorem unalignedByte_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < unalignedByteImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk unalignedByteImage s i := by
  have size : unalignedByteImage.length = 6 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · sail_decode32 (0x0004ce03#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk unalignedByteImage[j]!) 0)
  · sail_decode32 (0x01c38023#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk unalignedByteImage[j]!) 1)
  · sail_decode16 (0x0485#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk unalignedByteImage[j]!) 2)
  · sail_decode16 (0x0385#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk unalignedByteImage[j]!) 3)
  · sail_decode16 (0x12fd#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk unalignedByteImage[j]!) 4)
  · sail_decode32 (0xfe0299e3#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk unalignedByteImage[j]!) 5)

end Crypto.SHA512Update.RISCV64
