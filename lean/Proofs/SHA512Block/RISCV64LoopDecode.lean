import Proofs.SHA512Block.SailSHA512BlockReturnDecode
import Proofs.SHA512Block.SailSHA512BlockGateDecode
import Proofs.SHA512Block.SailSHA512BlockSaveDecode
import Proofs.SHA512Block.RISCV64OneBlockImages
import Proofs.SHA512Block.SailSHA512BlockHeaderDecode
import Proofs.SHA512Block.SailSHA512BlockTailDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.RISCV64.SailPort

theorem blockHeader_decode (m : RegisterMachine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < blockHeaderImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk blockHeaderImage m n := by
  apply sha512blockheaderDecodeAtStarts m profile
  have indexes : List.range blockHeaderImage.length = checkedSHA512BlockHeaderStarts :=
    Option.some.inj sha512blockheaderDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

theorem blockTail_decode (m : RegisterMachine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < blockTailImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk blockTailImage m n := by
  apply sha512blocktailDecodeAtStarts m profile
  have indexes : List.range blockTailImage.length = checkedSHA512BlockTailStarts :=
    Option.some.inj sha512blocktailDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

theorem blockSave_decode (m : RegisterMachine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < blockSaveImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk blockSaveImage m n := by
  apply sha512blocksaveDecodeAtStarts m profile
  have indexes : List.range blockSaveImage.length = checkedSHA512BlockSaveStarts :=
    Option.some.inj sha512blocksaveDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

theorem blockGate_decode (m : RegisterMachine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < blockGateImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk blockGateImage m n := by
  apply sha512blockgateDecodeAtStarts m profile
  have indexes : List.range blockGateImage.length = checkedSHA512BlockGateStarts :=
    Option.some.inj sha512blockgateDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

theorem blockReturn_decode (m : RegisterMachine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < blockReturnImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk blockReturnImage m n := by
  apply sha512blockreturnDecodeAtStarts m profile
  have indexes : List.range blockReturnImage.length = checkedSHA512BlockReturnStarts :=
    Option.some.inj sha512blockreturnDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

end Crypto.SHA512Block.RISCV64
