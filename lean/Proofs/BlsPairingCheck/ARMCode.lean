import Proofs.BlsPairingCheck.ARMImage
import Proofs.BlsFp12CyclotomicPow.ARMCode

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.BlsPairingCheck.Image
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy)
open Arm64 (Instr Reg)

def program := routineImage arm64Instructions

def one (site : Int) (dst : Reg) (off : Nat) (zeros : Nat) : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta-site-56)),addImm .x11 .x11 56,
    addImm .x12 dst (BitVec.ofNat 12 off)] ++ (List.replicate 3 pairCopy).flatten ++
    [addImm .x12 dst (BitVec.ofNat 12 (off+48))] ++
    List.replicate zeros (.stp .W64 .xzr .xzr (.PostIndex .x12 16#64))

def capture : List Instr := saveCode 96#64 ++
  [move .x19 .x0,move .x20 .x1,move .x21 .x2,.ldr .W64 .X64 false .x22 (.Offset .x19 0),
   addImm .x23 .x19 8,.moveWide .W64 .MOVZ .x24 0 0]

def initAcc := one 52 .x20 0 33

def testPair : List Instr :=
  [.ldp .W64 false .x10 .x11 (.PostIndex .x12 16),
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x11 .LSL 0]

def zero (off : BitVec 12) (n : Nat) : List Instr :=
  [addImm .x12 (if n = 33 then .x20 else .x23) off,.moveWide .W64 .MOVZ .x9 0 0] ++
  (List.replicate n testPair).flatten ++ [.addSubImm .W64 .SUBS .xzr .x9 0 false]

def call (site delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta-site))
def g2Args : List Instr :=
  [.moveWide .W64 .MOVZ .x9 576 0,.dataProc3 .W64 .MADD .x25 .x24 .x9 .x20,
   addImm .x25 .x25 1152,addImm .x0 .x23 144,addImm .x1 .x25 0]
def g1Args : List Instr := [addImm .x0 .x23 0,addImm .x1 .x25 192]
def advance : List Instr := [addImm .x24 .x24 1]
def bump : List Instr := [addImm .x23 .x23 432,.addSubImm .W64 .SUBS .x22 .x22 1 false]
def full : List Instr := [.addSubImm .W64 .SUBS .xzr .x24 4 false]
def conjArgs : List Instr := [addImm .x0 .x20 576,addImm .x1 .x20 1152]
def millerArgs := conjArgs ++ [move .x2 .x24,addImm .x3 .x20 3456]
def mulArgs : List Instr := [addImm .x0 .x20 0,addImm .x1 .x20 1152,addImm .x2 .x20 576]
def copyStart : List Instr := [addImm .x11 .x20 576,.moveWide .W64 .MOVZ .x9 0 0]
def copyBody : List Instr :=
  [.ldr .W64 .X64 false .x10 (.RegOffset .x11 .x9 .UXTX 0),
   .str .X64 .x10 (.RegOffset .x20 .x9 .UXTX 0),addImm .x9 .x9 8,
   .addSubImm .W64 .SUBS .xzr .x9 576 false]
def reset : List Instr := [.moveWide .W64 .MOVZ .x24 0 0]
def finalArgs : List Instr :=
  [.moveWide .W64 .MOVZ .x9 2888 0,.str .X64 .x9 (.Offset .x20 1152)] ++ mulArgs

def comparePair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x13 16),.ldp .W64 false .x11 .x12 (.PostIndex .x14 16),
   .logicalShift .W64 .EOR .x9 .x9 .x11 .LSL 0,.logicalShift .W64 .EOR .x10 .x10 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x9 .LSL 0,.logicalShift .W64 .ORR .x15 .x15 .x10 .LSL 0]

def compareOne : List Instr :=
  [.adr false .x9 (BitVec.ofInt 64 (arm64OneDelta-540-56)),addImm .x9 .x9 56,
   addImm .x13 .x20 576,addImm .x14 .x9 0,.moveWide .W64 .MOVZ .x15 0 0] ++
  (List.replicate 3 comparePair).flatten ++ [.addSubImm .W64 .SUBS .xzr .x15 0 false]

def publish : List Instr :=
  [.condSelect .W64 .CSINC .x9 .xzr .xzr .NE,.str .X64 .x9 (.Offset .x21 0)]
def release := publish ++ restoreCode 96#64

def code := capture ++ initAcc ++ [.cbz .W64 false .x22 292] ++
  zero 96 3 ++ [.bCond .EQ 132] ++ zero 336 6 ++ [.bCond .EQ 44] ++
  g2Args ++ [call 388 arm64G2AffineDelta] ++ g1Args ++ [call 400 arm64G1AffineDelta] ++
  advance ++ bump ++ [.bCond .EQ 12] ++ full ++ [.bCond .NE (-196#64),.cbz .W64 false .x24 88] ++
  millerArgs ++ [call 448 arm64MillerDelta] ++ conjArgs ++ [call 460 arm64ConjugateDelta] ++
  mulArgs ++ [call 476 arm64MultiplyDelta] ++ copyStart ++ copyBody ++ [.bCond .NE (-16#64)] ++
  reset ++ [.cbz .W64 true .x22 (-284#64)] ++ finalArgs ++ [call 536 arm64FinalDelta] ++
  compareOne ++ [.bCond .NE 412] ++ zero 624 33 ++ release

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem fragments :
    checkStraightLine program 0 capture = true ∧
    checkStraightLine program 52 initAcc = true ∧
    checkStraightLine program 228 (zero 96 3) = true ∧
    checkStraightLine program 280 (zero 336 6) = true ∧
    checkStraightLine program 368 g2Args = true ∧
    checkStraightLine program 392 g1Args = true ∧
    checkStraightLine program 404 advance = true ∧
    checkStraightLine program 408 bump = true ∧
    checkStraightLine program 420 full = true ∧
    checkStraightLine program 432 millerArgs = true ∧
    checkStraightLine program 452 conjArgs = true ∧
    checkStraightLine program 464 mulArgs = true ∧
    checkStraightLine program 480 copyStart = true ∧
    checkStraightLine program 488 copyBody = true ∧
    checkStraightLine program 508 reset = true ∧
    checkStraightLine program 516 finalArgs = true ∧
    checkStraightLine program 540 compareOne = true ∧
    checkStraightLine program 640 (zero 624 33) = true ∧
    checkStraightLine program 1048 release = true := by
  decide +kernel

#print axioms exact_code
#print axioms fragments

end Crypto.BlsPairingCheck.ARM64
