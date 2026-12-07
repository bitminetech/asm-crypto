import Models.BlsG2CompressImage
import Proofs.BlsG1Double.ARMZero

namespace Crypto.BlsG2Compress.ARM64

open Arm64
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (callerEnter addImm)
open Crypto.HMACSHA256.ARM64 (restoreCode)
open Crypto.BlsG1Double.ARM64 (testPair compare)

def capture : List Instr := callerEnter 208 ++ [move .x19 .x0, move .x20 .x1]

def scan : List Instr := [addImm .x12 .x19 192, .moveWide .W64 .MOVZ .x9 0#16 0] ++ (List.replicate 6 testPair).flatten

def infinityFlag : Instr := .condSelect .W64 .CSINC .x21 .xzr .xzr .NE

def entry : List Instr := capture ++ scan ++ [compare, infinityFlag]

def prepareAffine : List Instr := [addImm .x0 .x19 0, addImm .x1 .sp 0]
def prepareHigh : List Instr := [addImm .x0 .x20 0, addImm .x1 .sp 48]
def prepareLow : List Instr := [addImm .x0 .x20 48, addImm .x1 .sp 0]
def prepareSign : List Instr := [addImm .x0 .sp 192, addImm .x1 .sp 96]

def calls : List Instr :=
  prepareAffine ++ [.bl (BitVec.ofInt 64 (arm64AffineDelta - 136))] ++
  prepareHigh ++ [.bl (BitVec.ofInt 64 (arm64ToBytesDelta - 148))] ++
  prepareLow ++ [.bl (BitVec.ofInt 64 (arm64ToBytesDelta - 160))] ++
  prepareSign ++ [.bl (BitVec.ofInt 64 (arm64SignBitDelta - 172))]

def emit : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .sp 192),
   .ldr .W32 .B8 false .x10 (.Offset .x20 0),
   .logicalImm .W32 .ORR .x10 .x10 0x0000008000000080,
   .logicalShift .W32 .ORR .x10 .x10 .x21 .LSL 6,
   .logicalShift .W32 .ORR .x10 .x10 .x9 .LSL 5,
   .str .B8 .x10 (.Offset .x20 0)]

def finish : List Instr := [.moveWide .W64 .MOVZ .x0 0 0, addImm .sp .sp 208] ++ restoreCode 96#64

def code : List Instr := entry ++ calls ++ emit ++ finish

set_option maxRecDepth 15000 in
theorem exact_code : arm64Instructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsG2Compress.ARM64
