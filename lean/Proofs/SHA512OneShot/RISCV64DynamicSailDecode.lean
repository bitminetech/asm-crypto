import Proofs.SHA512OneShot.RISCV64FinalClear
import Proofs.SHA512OneShot.RISCV64UpdateControl
import Models.RISCV64SailDecodePoly

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.SHA512SeedImage.RISCV64 (final)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

def clearSetupImage := (final.drop 37).take 2
def clearWordImage := (final.drop 39).take 4

private theorem updateFullCallDecode_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk updateFullCallImage s 0 := by
  sail_decode16 (0x8522#16) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk updateFullCallImage[index]!) 0)

private theorem updateFullCallDecode_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk updateFullCallImage s 1 := by
  sail_decode16 (0x85a6#16) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk updateFullCallImage[index]!) 1)

private theorem updateFullCallDecode_2 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk updateFullCallImage s 2 := by
  sail_decode32 (0x761293#32) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk updateFullCallImage[index]!) 2)

private theorem updateFullCallDecode_3 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk updateFullCallImage s 3 := by
  sail_decode16 (0x9496#16) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk updateFullCallImage[index]!) 3)

private theorem updateFullCallDecode_4 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk updateFullCallImage s 4 := by
  sail_decode32 (0x182000ef#32) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk updateFullCallImage[index]!) 4)

theorem updateFullCall_sailDecode (s : RegisterMachine) (n : Nat) (profile : DecodeProfile s)
    (bound : n < updateFullCallImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk updateFullCallImage s n := by
  have width : updateFullCallImage.length = 5 := by decide +kernel
  rw [width] at bound
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact updateFullCallDecode_0 s profile
  · exact updateFullCallDecode_1 s profile
  · exact updateFullCallDecode_2 s profile
  · exact updateFullCallDecode_3 s profile
  · exact updateFullCallDecode_4 s profile

private theorem extraBlockCallDecode_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk extraBlockCallImage s 0 := by
  sail_decode16 (0x8522#16) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk extraBlockCallImage[index]!) 0)

private theorem extraBlockCallDecode_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk extraBlockCallImage s 1 := by
  sail_decode16 (0x85ca#16) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk extraBlockCallImage[index]!) 1)

private theorem extraBlockCallDecode_2 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk extraBlockCallImage s 2 := by
  sail_decode16 (0x4605#16) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk extraBlockCallImage[index]!) 2)

private theorem extraBlockCallDecode_3 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk extraBlockCallImage s 3 := by
  sail_decode32 (0xdc000ef#32) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk extraBlockCallImage[index]!) 3)

theorem extraBlockCall_sailDecode (s : RegisterMachine) (n : Nat) (profile : DecodeProfile s)
    (bound : n < extraBlockCallImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk extraBlockCallImage s n := by
  have width : extraBlockCallImage.length = 4 := by decide +kernel
  rw [width] at bound
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact extraBlockCallDecode_0 s profile
  · exact extraBlockCallDecode_1 s profile
  · exact extraBlockCallDecode_2 s profile
  · exact extraBlockCallDecode_3 s profile

private theorem clearSetupDecode_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk clearSetupImage s 0 := by
  sail_decode16 (0x4281#16) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk clearSetupImage[index]!) 0)

private theorem clearSetupDecode_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk clearSetupImage s 1 := by
  sail_decode32 (0x7000313#32) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk clearSetupImage[index]!) 1)

theorem clearSetup_sailDecode (s : RegisterMachine) (n : Nat) (profile : DecodeProfile s)
    (bound : n < clearSetupImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk clearSetupImage s n := by
  have width : clearSetupImage.length = 2 := by decide +kernel
  rw [width] at bound
  have cases : n = 0 ∨ n = 1 := by omega
  rcases cases with rfl | rfl
  · exact clearSetupDecode_0 s profile
  · exact clearSetupDecode_1 s profile

private theorem clearWordDecode_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk clearWordImage s 0 := by
  sail_decode32 (0x5903b3#32) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk clearWordImage[index]!) 0)

private theorem clearWordDecode_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk clearWordImage s 1 := by
  sail_decode32 (0x3b023#32) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk clearWordImage[index]!) 1)

private theorem clearWordDecode_2 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk clearWordImage s 2 := by
  sail_decode16 (0x2a1#16) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk clearWordImage[index]!) 2)

private theorem clearWordDecode_3 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk clearWordImage s 3 := by
  sail_decode32 (0xfe62ebe3#32) in s under profile as polyInstruction
    agrees ((fun index => decodeChunk clearWordImage[index]!) 3)

theorem clearWord_sailDecode (s : RegisterMachine) (n : Nat) (profile : DecodeProfile s)
    (bound : n < clearWordImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk clearWordImage s n := by
  have width : clearWordImage.length = 4 := by decide +kernel
  rw [width] at bound
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact clearWordDecode_0 s profile
  · exact clearWordDecode_1 s profile
  · exact clearWordDecode_2 s profile
  · exact clearWordDecode_3 s profile

end Crypto.SHA512OneShot.RISCV64
