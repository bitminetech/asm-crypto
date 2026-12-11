import Proofs.X25519Invert.RISCV64Program

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem invertAgrees0 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 0 := by
  sail_decode16 (0x7171#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 0)

private theorem invertAgrees1 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 1 := by
  sail_decode16 (0xe086#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 1)

private theorem invertAgrees2 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 2 := by
  sail_decode16 (0xe4a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 2)

private theorem invertAgrees3 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 3 := by
  sail_decode16 (0xe8a6#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 3)

private theorem invertAgrees4 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 4 := by
  sail_decode16 (0xecca#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 4)

private theorem invertAgrees5 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 5 := by
  sail_decode16 (0xf0ce#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 5)

private theorem invertAgrees6 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 6 := by
  sail_decode16 (0xf4d2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 6)

private theorem invertAgrees7 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 7 := by
  sail_decode16 (0xf8d6#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 7)

private theorem invertAgrees8 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 8 := by
  sail_decode16 (0xfcda#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 8)

private theorem invertAgrees9 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 9 := by
  sail_decode16 (0xe15e#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 9)

private theorem invertAgrees10 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 10 := by
  sail_decode16 (0xe562#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 10)

private theorem invertAgrees11 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 11 := by
  sail_decode16 (0xe966#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 11)

private theorem invertAgrees12 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 12 := by
  sail_decode16 (0xed6a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 12)

private theorem invertAgrees13 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 13 := by
  sail_decode16 (0xf16e#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 13)

private theorem invertAgrees14 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 14 := by
  sail_decode16 (0x84ae#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 14)

private theorem invertAgrees15 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 15 := by
  sail_decode16 (0x89aa#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 15)

private theorem invertAgrees16 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 16 := by
  sail_decode16 (0x4285#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 16)

private theorem invertAgrees17 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 17 := by
  sail_decode16 (0xf016#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 17)

private theorem invertAgrees18 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 18 := by
  sail_decode16 (0xf402#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 18)

private theorem invertAgrees19 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 19 := by
  sail_decode16 (0xf802#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 19)

private theorem invertAgrees20 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 20 := by
  sail_decode16 (0xfc02#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 20)

private theorem invertAgrees21 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 21 := by
  sail_decode32 (0x0fe00913#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 21)

private theorem invertAgrees22 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 22 := by
  sail_decode16 (0x1008#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 22)

private theorem invertAgrees23 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 23 := by
  sail_decode16 (0x100c#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 23)

private theorem invertAgrees24 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 24 := by
  sail_decode16 (0x860a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 24)

private theorem invertAgrees25 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 25 := by
  sail_decode32 (0x07c000ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 25)

private theorem invertAgrees26 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 26 := by
  sail_decode32 (0x00695293#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 26)

private theorem invertAgrees27 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 27 := by
  sail_decode16 (0x028e#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 27)

private theorem invertAgrees28 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 28 := by
  sail_decode32 (0x00000317#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 28)

private theorem invertAgrees29 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 29 := by
  sail_decode32 (0x59a30313#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 29)

private theorem invertAgrees30 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 30 := by
  sail_decode16 (0x9316#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 30)

private theorem invertAgrees31 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 31 := by
  sail_decode32 (0x00033303#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 31)

private theorem invertAgrees32 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 32 := by
  sail_decode32 (0x01235333#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 32)

private theorem invertAgrees33 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 33 := by
  sail_decode32 (0x00137313#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 33)

private theorem invertAgrees34 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 34 := by
  sail_decode32 (0x00030863#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 34)

private theorem invertAgrees35 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 35 := by
  sail_decode16 (0x850a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 35)

private theorem invertAgrees36 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 36 := by
  sail_decode16 (0x85ce#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 36)

private theorem invertAgrees37 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 37 := by
  sail_decode16 (0x1010#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 37)

private theorem invertAgrees38 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 38 := by
  sail_decode32 (0x052000ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 38)

private theorem invertAgrees39 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 39 := by
  sail_decode16 (0xa809#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 39)

private theorem invertAgrees40 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 40 := by
  sail_decode16 (0x6282#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 40)

private theorem invertAgrees41 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 41 := by
  sail_decode16 (0xf016#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 41)

private theorem invertAgrees42 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 42 := by
  sail_decode16 (0x62a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 42)

private theorem invertAgrees43 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 43 := by
  sail_decode16 (0xf416#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 43)

private theorem invertAgrees44 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 44 := by
  sail_decode16 (0x62c2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 44)

private theorem invertAgrees45 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 45 := by
  sail_decode16 (0xf816#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 45)

private theorem invertAgrees46 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 46 := by
  sail_decode16 (0x62e2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 46)

private theorem invertAgrees47 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 47 := by
  sail_decode16 (0xfc16#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 47)

private theorem invertAgrees48 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 48 := by
  sail_decode16 (0x197d#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 48)

private theorem invertAgrees49 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 49 := by
  sail_decode32 (0xfa095ce3#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 49)

private theorem invertAgrees50 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 50 := by
  sail_decode16 (0x7282#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 50)

private theorem invertAgrees51 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 51 := by
  sail_decode32 (0x0054b023#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 51)

private theorem invertAgrees52 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 52 := by
  sail_decode16 (0x72a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 52)

private theorem invertAgrees53 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 53 := by
  sail_decode32 (0x0054b423#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 53)

private theorem invertAgrees54 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 54 := by
  sail_decode16 (0x72c2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 54)

private theorem invertAgrees55 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 55 := by
  sail_decode32 (0x0054b823#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 55)

private theorem invertAgrees56 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 56 := by
  sail_decode16 (0x72e2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 56)

private theorem invertAgrees57 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 57 := by
  sail_decode32 (0x0054bc23#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 57)

private theorem invertAgrees58 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 58 := by
  sail_decode16 (0x6086#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 58)

private theorem invertAgrees59 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 59 := by
  sail_decode16 (0x6426#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 59)

private theorem invertAgrees60 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 60 := by
  sail_decode16 (0x64c6#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 60)

private theorem invertAgrees61 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 61 := by
  sail_decode16 (0x6966#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 61)

private theorem invertAgrees62 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 62 := by
  sail_decode16 (0x7986#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 62)

private theorem invertAgrees63 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 63 := by
  sail_decode16 (0x7a26#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 63)

private theorem invertAgrees64 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 64 := by
  sail_decode16 (0x7ac6#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 64)

private theorem invertAgrees65 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 65 := by
  sail_decode16 (0x7b66#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 65)

private theorem invertAgrees66 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 66 := by
  sail_decode16 (0x6b8a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 66)

private theorem invertAgrees67 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 67 := by
  sail_decode16 (0x6c2a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 67)

private theorem invertAgrees68 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 68 := by
  sail_decode16 (0x6cca#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 68)

private theorem invertAgrees69 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 69 := by
  sail_decode16 (0x6d6a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 69)

private theorem invertAgrees70 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 70 := by
  sail_decode16 (0x7d8a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 70)

private theorem invertAgrees71 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 71 := by
  sail_decode16 (0x614d#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 71)

private theorem invertAgrees72 (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s 72 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions[idx]!) 72)

theorem x25519InvertDecode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (inside : i < Crypto.X25519.Invert.RISCV64.instructions.length) : ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.instructions s i := by
  have fits : i < 73 := by simpa only [show Crypto.X25519.Invert.RISCV64.instructions.length = 73 by decide +kernel] using inside
  have member : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] := by
    simpa only [show List.range 73 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] by decide +kernel] using List.mem_range.mpr fits
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact invertAgrees0 s profile
  · exact invertAgrees1 s profile
  · exact invertAgrees2 s profile
  · exact invertAgrees3 s profile
  · exact invertAgrees4 s profile
  · exact invertAgrees5 s profile
  · exact invertAgrees6 s profile
  · exact invertAgrees7 s profile
  · exact invertAgrees8 s profile
  · exact invertAgrees9 s profile
  · exact invertAgrees10 s profile
  · exact invertAgrees11 s profile
  · exact invertAgrees12 s profile
  · exact invertAgrees13 s profile
  · exact invertAgrees14 s profile
  · exact invertAgrees15 s profile
  · exact invertAgrees16 s profile
  · exact invertAgrees17 s profile
  · exact invertAgrees18 s profile
  · exact invertAgrees19 s profile
  · exact invertAgrees20 s profile
  · exact invertAgrees21 s profile
  · exact invertAgrees22 s profile
  · exact invertAgrees23 s profile
  · exact invertAgrees24 s profile
  · exact invertAgrees25 s profile
  · exact invertAgrees26 s profile
  · exact invertAgrees27 s profile
  · exact invertAgrees28 s profile
  · exact invertAgrees29 s profile
  · exact invertAgrees30 s profile
  · exact invertAgrees31 s profile
  · exact invertAgrees32 s profile
  · exact invertAgrees33 s profile
  · exact invertAgrees34 s profile
  · exact invertAgrees35 s profile
  · exact invertAgrees36 s profile
  · exact invertAgrees37 s profile
  · exact invertAgrees38 s profile
  · exact invertAgrees39 s profile
  · exact invertAgrees40 s profile
  · exact invertAgrees41 s profile
  · exact invertAgrees42 s profile
  · exact invertAgrees43 s profile
  · exact invertAgrees44 s profile
  · exact invertAgrees45 s profile
  · exact invertAgrees46 s profile
  · exact invertAgrees47 s profile
  · exact invertAgrees48 s profile
  · exact invertAgrees49 s profile
  · exact invertAgrees50 s profile
  · exact invertAgrees51 s profile
  · exact invertAgrees52 s profile
  · exact invertAgrees53 s profile
  · exact invertAgrees54 s profile
  · exact invertAgrees55 s profile
  · exact invertAgrees56 s profile
  · exact invertAgrees57 s profile
  · exact invertAgrees58 s profile
  · exact invertAgrees59 s profile
  · exact invertAgrees60 s profile
  · exact invertAgrees61 s profile
  · exact invertAgrees62 s profile
  · exact invertAgrees63 s profile
  · exact invertAgrees64 s profile
  · exact invertAgrees65 s profile
  · exact invertAgrees66 s profile
  · exact invertAgrees67 s profile
  · exact invertAgrees68 s profile
  · exact invertAgrees69 s profile
  · exact invertAgrees70 s profile
  · exact invertAgrees71 s profile
  · exact invertAgrees72 s profile

end Crypto.RISCV64.SailPort
