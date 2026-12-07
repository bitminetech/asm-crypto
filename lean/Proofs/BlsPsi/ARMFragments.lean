import Proofs.BlsPsi.ARMCode
import Proofs.BlsPsi2.ARMScan
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsPsi.ARM64

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

open Arm64
open Crypto.BlsPsi2.ARM64 (bitwise gather)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerLeave checkStraightLine routineImage decodeAt)
open Crypto.HMACSHA256.ARM64 (saveCode)

def clear (r : Reg) : Instr := .moveWide .W64 .MOVZ r 0 0

def capture : List Instr :=
  saveCode 96#64 ++
    [.addSubImm .W64 .SUB .sp .sp 288 false,move .x20 .x0,move .x19 .x1,addImm .x12 .x20 192,clear .x9]

def finiteMask : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x9 0 false,.condSelect .W64 .CSINV .x22 .xzr .xzr .EQ]

def affineArgs : List Instr := [addImm .x0 .x20 0,addImm .x1 .sp 0]

def copyPair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16),.stp .W64 .x9 .x10 (.PostIndex .x12 16)]

def copyReal (y : Bool) : List Instr :=
  [addImm .x11 .sp (if y then 96 else 0),addImm .x12 .sp 192] ++ copyPair ++ copyPair ++ copyPair

def negArgs (y : Bool) : List Instr :=
  [addImm .x0 .sp 240,addImm .x1 .sp (if y then 144 else 48)]

def mulArgs (y : Bool) : List Instr :=
  [addImm .x0 .sp (if y then 96 else 0),addImm .x1 .x21 (if y then 96 else 0),addImm .x2 .sp 192]

def multiplierSetup : List Instr :=
  [.adr false .x21 (BitVec.ofInt 64 (arm64MultipliersDelta-140))]

def normalizeCandidate : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta-264)),addImm .x11 .x11 56,addImm .x12 .sp 192] ++
  copyPair ++ copyPair ++ copyPair ++
  [addImm .x12 .sp 240,
    .stp .W64 .xzr .xzr (.PostIndex .x12 16),
    .stp .W64 .xzr .xzr (.PostIndex .x12 16),
    .stp .W64 .xzr .xzr (.PostIndex .x12 16)]

def selectArgs : List Instr :=
  [move .x13 .x20,addImm .x14 .sp 0,move .x16 .x19,.moveWide .W64 .MOVZ .x15 18 0]

def selectPair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x13 16),
   .ldp .W64 false .x11 .x12 (.PostIndex .x14 16),
   bitwise .EOR .x11 .x9 .x11,bitwise .EOR .x12 .x10 .x12,
   bitwise .AND .x11 .x11 .x22,bitwise .AND .x12 .x12 .x22,
   bitwise .EOR .x9 .x9 .x11,bitwise .EOR .x10 .x10 .x12,
   .stp .W64 .x9 .x10 (.PostIndex .x16 16)]

def decrement : Instr := .addSubImm .W64 .SUBS .x15 .x15 1 false
def loopBack : Instr := .bCond .NE (-40#64)
def leave : List Instr := clear .x0 :: callerLeave 288

def checked := checkStraightLine (routineImage arm64Instructions)

theorem capture_checked : checked 0 capture = true := by decide +kernel

theorem scan_checked (i : Fin 6) : checked (48+12*i.val) gather = true := by
  fin_cases i <;> decide +kernel

theorem affine_checked : checked 120 (finiteMask ++ affineArgs) = true := by decide +kernel

theorem lower_checked :
    checked 140 (multiplierSetup ++ copyReal false ++ negArgs false) = true ∧
    checked 188 (mulArgs false) = true := by decide +kernel

theorem upper_checked :
    checked 204 (copyReal true ++ negArgs true) = true ∧ checked 248 (mulArgs true) = true := by decide +kernel

theorem select_checked :
    checked 264 (normalizeCandidate ++ selectArgs) = true ∧
    checked 332 (selectPair ++ [decrement]) = true ∧
    decodeAt (routineImage arm64Instructions) 372 = some loopBack := by decide +kernel

theorem leave_checked : checked 376 leave = true := by decide +kernel

inductive Site
  | affine | negX | mulX | negY | mulY
  deriving DecidableEq

def Site.offset : Site → Nat
  | .affine => 136
  | .negX => 184
  | .mulX => 200
  | .negY => 244
  | .mulY => 260

def Site.delta : Site → Int
  | .affine => arm64AffineDelta
  | .negX | .negY => arm64NegDelta
  | .mulX | .mulY => arm64MulDelta

def Site.branch (s : Site) : BitVec 64 := BitVec.ofInt 64 (s.delta - s.offset)

theorem dispatch_checked (s : Site) :
    decodeAt (routineImage arm64Instructions) s.offset = some (.bl s.branch) := by
  cases s <;> decide +kernel

end Crypto.BlsPsi.ARM64
