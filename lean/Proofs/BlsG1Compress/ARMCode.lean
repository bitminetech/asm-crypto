import Models.BlsG1CompressImage
import Proofs.BlsG1Double.ARMZero

namespace Crypto.BlsG1Compress.ARM64

open Arm64
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (callerEnter addImm)
open Crypto.HMACSHA256.ARM64 (restoreCode)
open Crypto.BlsG1Double.ARM64 (zeroTest)

def capture : List Instr := callerEnter 112 ++ [move .x20 .x0, move .x19 .x1]

def infinityFlag : Instr := .condSelect .W64 .CSINC .x21 .xzr .xzr .NE

def entry : List Instr := capture ++ zeroTest ++ [infinityFlag]

def prepareAffine : List Instr := [addImm .x0 .x20 0, addImm .x1 .sp 0]

def prepareToBytes : List Instr := [addImm .x0 .x19 0, addImm .x1 .sp 0]

def prepareSignBit : List Instr := [addImm .x0 .sp 96, addImm .x1 .sp 48]

def calls : List Instr :=
  prepareAffine ++ [.bl (BitVec.ofInt 64 (arm64AffineDelta - 100))] ++
  prepareToBytes ++ [.bl (BitVec.ofInt 64 (arm64ToBytesDelta - 112))] ++
  prepareSignBit ++ [.bl (BitVec.ofInt 64 (arm64SignBitDelta - 124))]

def emit : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .sp 96),
   .ldr .W32 .B8 false .x10 (.Offset .x19 0),
   .logicalImm .W32 .ORR .x10 .x10 0x0000008000000080,
   .logicalShift .W32 .ORR .x10 .x10 .x21 .LSL 6,
   .logicalShift .W32 .ORR .x10 .x10 .x9 .LSL 5,
   .str .B8 .x10 (.Offset .x19 0)]

def finish : List Instr :=
  [.moveWide .W64 .MOVZ .x0 0 0, addImm .sp .sp 112] ++ restoreCode 96#64

def code : List Instr := entry ++ calls ++ emit ++ finish

theorem exact_code : arm64Instructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsG1Compress.ARM64
