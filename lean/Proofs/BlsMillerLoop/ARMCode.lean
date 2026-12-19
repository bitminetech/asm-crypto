import Proofs.BlsMillerLoop.ARMImage
import Proofs.BlsFp12CyclotomicPow.ARMCode

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7000000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.BlsMillerLoop.Image
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy)
open Arm64 (Instr Reg)

def program := routineImage arm64Instructions

def beginPass : List Instr := [move .x25 .x20,move .x26 .x21]
def capture : List Instr := saveCode 96#64 ++
  [move .x19 .x0,move .x20 .x1,move .x21 .x2,move .x22 .x3] ++ beginPass

def one (site : Int) (dst : Reg) (off : Nat) (zeros : Nat) : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta-site-56)),addImm .x11 .x11 56,
    addImm .x12 dst (BitVec.ofNat 12 off)] ++ (List.replicate 3 pairCopy).flatten ++
    [addImm .x12 dst (BitVec.ofNat 12 (off+48))] ++
    List.replicate zeros (.stp .W64 .xzr .xzr (.PostIndex .x12 16#64))

def bump : List Instr := [addImm .x25 .x25 576,.addSubImm .W64 .SUBS .x26 .x26 1 false]

def seed : List Instr :=
  [addImm .x11 .x25 0,addImm .x12 .x25 288] ++ (List.replicate 12 pairCopy).flatten ++
    one 156 .x25 480 3 ++ bump

def initAcc : List Instr := one 220 .x19 0 33 ++
  [.adr false .x9 (BitVec.ofInt 64 (arm64XDelta - 392)),.ldr .W64 .X64 false .x23 (.Offset .x9 0#64),
   .moveWide .W64 .MOVZ .x24 62 0]

def call (site delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta-site))
def squareArgs : List Instr := [addImm .x0 .x19 0,addImm .x1 .x22 0]
def mulArgs : List Instr := squareArgs ++ [addImm .x2 .x22 288]
def stepArgs (add : Bool) : List Instr :=
  if add then [addImm .x0 .x25 288,move .x1 .x25,addImm .x2 .x25 192,move .x3 .x22]
  else [addImm .x0 .x25 288,addImm .x1 .x25 192,move .x2 .x22]

def copyStart (sq : Bool) : List Instr :=
  (if sq then [] else [addImm .x11 .x22 288]) ++ [.moveWide .W64 .MOVZ .x9 0 0]

def copyBody (sq : Bool) : List Instr :=
  [.ldr .W64 .X64 false .x10 (.RegOffset (if sq then .x22 else .x11) .x9 .UXTX 0),
   .str .X64 .x10 (.RegOffset .x19 .x9 .UXTX 0),addImm .x9 .x9 8,
   .addSubImm .W64 .SUBS .xzr .x9 576 false]

def copy (sq : Bool) := copyStart sq ++ copyBody sq ++ [.bCond .NE (-16#64)]
def testBit : Instr := .dataProc2 .W64 .LSRV .x9 .x23 .x24
def skip : Instr := .tbz .W32 false .x9 0 88#64
def finishBit : Instr := .addSubImm .W64 .SUBS .x24 .x24 1 false
def stepSite (add : Bool) := if add then 560 else 468
def mulSite (add : Bool) := if add then 576 else 484

def sweep (add : Bool) := beginPass ++ stepArgs add ++
  [call (stepSite add) (if add then arm64AddDelta else arm64DoubleDelta)] ++
  mulArgs ++ [call (mulSite add) arm64MulLineDelta] ++ copy false ++ bump ++
  [.bCond .NE (if add then -72#64 else -68#64)]

def code := capture ++ seed ++ [.bCond .NE (-164#64)] ++ initAcc ++
  [.addSubImm .W64 .SUBS .xzr .x24 62 false,.bCond .EQ 40] ++ squareArgs ++
  [call 420 arm64SquareDelta] ++ copy true ++ sweep false ++ [testBit,skip] ++ sweep true ++
  [finishBit,.bCond .GE (-220#64)] ++ restoreCode 96#64

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem fragments :
    checkStraightLine program 0 capture = true ∧
    checkStraightLine program 52 seed = true ∧
    checkStraightLine program 220 initAcc = true ∧
    checkStraightLine program 412 squareArgs = true ∧
    checkStraightLine program 424 (copyStart true) = true ∧
    checkStraightLine program 428 (copyBody true) = true ∧
    checkStraightLine program 448 beginPass = true ∧
    checkStraightLine program 456 (stepArgs false) = true ∧
    checkStraightLine program 472 mulArgs = true ∧
    checkStraightLine program 488 (copyStart false) = true ∧
    checkStraightLine program 496 (copyBody false) = true ∧
    checkStraightLine program 516 bump = true ∧
    checkStraightLine program 536 beginPass = true ∧
    checkStraightLine program 544 (stepArgs true) = true ∧
    checkStraightLine program 564 mulArgs = true ∧
    checkStraightLine program 580 (copyStart false) = true ∧
    checkStraightLine program 588 (copyBody false) = true ∧
    checkStraightLine program 608 bump = true ∧
    checkStraightLine program 628 (restoreCode 96#64) = true := by decide +kernel

#print axioms exact_code
#print axioms fragments

end Crypto.BlsMillerLoop.ARM64
