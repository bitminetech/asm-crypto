import Models.P256ModPowImage
import Proofs.P256ModMul.ARMEqual

namespace Crypto.P256.ModPow.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)

def address (dst src : Reg) (off : BitVec 12) : Instr := .addSubImm .W64 .ADD dst src off false

def copyWords (dst src : Reg) (outOff inOff : BitVec 12) : List Instr :=
  [address .x13 src inOff, address .x14 dst outOff,
   .ldp .W64 false .x9 .x10 (.Offset .x13 0), .ldp .W64 false .x11 .x12 (.Offset .x13 16),
   .stp .W64 .x9 .x10 (.Offset .x14 0), .stp .W64 .x11 .x12 (.Offset .x14 16)]

def enter : List Instr := saveCode 96 ++
  [.addSubImm .W64 .SUB .sp .sp 64 false, mov .x19 .x0, mov .x20 .x2, mov .x21 .x3] ++
  copyWords .sp .x1 0 0 ++ copyWords .sp .x21 32 40 ++ [movz .x22 255]

def prepare (offset : BitVec 12) : List Instr :=
  [address .x0 .sp 32, address .x1 .sp 32, address .x2 .sp offset, mov .x3 .x21]

def square : Instr := .bl (BitVec.ofNat 64 (multiplierOffset - 112))

def multiply : Instr := .bl (BitVec.ofNat 64 (multiplierOffset - 148))

def examineBit : List Instr :=
  [.bitfield .W64 .UBFM .x9 .x22 6 63,
   .ldr .W64 .X64 false .x10 (.RegOffset .x20 .x9 .UXTX 3),
   .dataProc2 .W64 .LSRV .x10 .x10 .x22]

def skip : Instr := .tbz .W32 false .x10 0 24

def latch : List Instr :=
  [.addSubImm .W64 .SUBS .x22 .x22 1 false, .bCond .GE (-60#64)]

def leave : List Instr :=
  copyWords .x19 .sp 0 32 ++ [address .sp .sp 64] ++ restoreCode 96

def code : List Instr :=
  enter ++ prepare 32 ++ [square] ++ examineBit ++ [skip] ++ prepare 0 ++ [multiply] ++ latch ++ leave

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem exact_code :
    instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code ∧
      code.length = 54 ∧ callSites = [112, 148] := by decide +kernel

end Crypto.P256.ModPow.ARM64
