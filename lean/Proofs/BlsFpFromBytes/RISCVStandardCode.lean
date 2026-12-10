import Models.BlsFpFromBytesStandardImage
import Proofs.BlsFpCanonical.RISCVCode
import Proofs.KzgFrFromDigest.RISCVCode

namespace Crypto.BlsFpFromBytes.StandardRISCV64

open Crypto.RISCV64 (Reg)
open Crypto.BlsFpFromBytes.Standard
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.BlsFpCanonical.RISCV64 (prologue epilogue)
def decodeWord (dest : Reg) (off : Nat) : List Op :=
  scalar (.load .byte dest 10 (BitVec.ofNat 64 off)) 4 ::
    (List.range 7).flatMap fun i =>
      [scalar (.slli dest dest 8) 2, scalar (.load .byte 31 10 (BitVec.ofNat 64 (off + i + 1))) 4,
        scalar (.or dest dest 31) 4]

def inputLoads : List Op :=
  decodeWord 12 40 ++ decodeWord 13 32 ++ decodeWord 14 24 ++
  decodeWord 15 16 ++ decodeWord 16 8 ++ decodeWord 17 0

def loadPrefix : List Op := prologue ++ [scalar (.add 9 0 11) 2] ++ inputLoads

def locate : List Op := [
  scalar (.auipc 29 0) 4,
  scalar (.addi 29 29 (BitVec.ofInt 64 (riscvPoolDelta - (474 : Int)))) 4,
  scalar (.addi 5 0 0) 2]

def compareWord (r : Reg) (offset : Nat) : List Op :=
  [scalar (.load .double 6 29 (BitVec.ofNat 64 offset)) 4, .sltu 7 r 6,
   .core (.core (.sub 28 r 6)), .sltu 28 28 5, scalar (.or 5 7 28) 4]

def compareLimbs : List Op := compareWord 12 0 ++ compareWord 13 8 ++
  compareWord 14 16 ++ compareWord 15 24 ++ compareWord 16 32 ++ compareWord 17 40

def beforeTest : List Op := loadPrefix ++ locate ++ compareLimbs

def testOffset : Nat := 604
def rejectOffset : Nat := 664

def test : Op := scalar (.branch .eq 5 0 (BitVec.ofNat 64 (rejectOffset - testOffset))) 4

def validSetup : List Op :=
  [scalar (.store .double 12 2 0) 2, scalar (.store .double 13 2 8) 2,
   scalar (.store .double 14 2 16) 2, scalar (.store .double 15 2 24) 2,
   scalar (.store .double 16 2 32) 2, scalar (.store .double 17 2 40) 2,
   scalar (.add 10 0 2) 2, scalar (.addi 11 29 104) 4, scalar (.add 12 0 9) 2]

def call : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (riscvMulDelta - riscvCallOffset))))
def tail (status : BitVec 64) : List Op := scalar (.addi 10 0 status) 2 :: epilogue
def program : List Op := beforeTest ++ [test] ++ validSetup ++ [call] ++ tail 0 ++ tail 10

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFpFromBytes.StandardRISCV64
