import Models.RISCV64SailDecodePoly
import Proofs.SHA512Blocks.RISCV64CallerHandoff

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.RISCV64.SailPort
open Crypto.SHA512CallerRebindImage.RISCV64

theorem countStore_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk final s 36 := by
  sail_decode16 (0xf4b2#16) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk final[i]!) 36)

theorem countPointer_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk final s 37 := by
  sail_decode16 (0x10b0#16) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk final[i]!) 37)

theorem countSites_sameParcels :
    (update.drop 43 |>.take 2) = (final.drop 36 |>.take 2) ∧
    (update.drop 54 |>.take 2) = (final.drop 36 |>.take 2) ∧
    (update.drop 95 |>.take 2) = (final.drop 36 |>.take 2) ∧
    (final.drop 77 |>.take 2) = (final.drop 36 |>.take 2) := by decide +kernel

set_option maxRecDepth 8192

theorem wrapperInit_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk entry s 17 := by
  sail_decode32 (0x3e000ef#32) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk entry[i]!) 17)

theorem wrapperUpdate_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk entry s 20 := by
  sail_decode32 (0x86000ef#32) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk entry[i]!) 20)

theorem wrapperFinal_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk entry s 23 := by
  sail_decode32 (0x19e000ef#32) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk entry[i]!) 23)

theorem updateCarry_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk update s 45 := by
  sail_decode32 (0x1e2000ef#32) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk update[i]!) 45)

theorem updateDirect_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk update s 56 := by
  sail_decode32 (0x1c2000ef#32) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk update[i]!) 56)

theorem updateBuffered_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk update s 97 := by
  sail_decode32 (0x154000ef#32) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk update[i]!) 97)

theorem finalExtra_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk final s 38 := by
  sail_decode32 (0xd8000ef#32) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk final[i]!) 38)

theorem finalLast_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk final s 79 := by
  sail_decode32 (0x54000ef#32) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk final[i]!) 79)

end Crypto.SHA512Blocks.RISCV64.Caller
