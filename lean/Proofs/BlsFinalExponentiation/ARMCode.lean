import Proofs.BlsFinalExponentiation.CallSites
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def capacity : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x1 0),
   .addSubImm .W64 .SUBS .xzr .x9 2888 false, .bCond .CS 12,
   .moveWide .W64 .MOVZ .x0 1 0, .b 304]

def capture : List Arm64.Instr :=
  saveCode 96#64 ++ capacity ++ [move .x19 .x2, move .x20 .x0, addImm .x21 .x1 8,
    .adr false .x22 (BitVec.ofInt 64 (arm64ExponentDelta - arm64ExponentOffset))]

def baseReg : Argument → Arm64.Reg
  | .data .input => .x20
  | .data .result => .x19
  | .data _ => .x21
  | .exponent _ => .x22

def arguments (site : Site) : List Arm64.Instr :=
  ([.x0, .x1, .x2].zip site.arguments).map (fun (r, operand) => addImm r (baseReg operand) operand.offset)

def call (site : Site) (offset : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (site.op.arm64Delta - offset))

def code : List Arm64.Instr :=
  capture ++ ((plan.zip arm64CallSites).map (fun (site, off) => arguments site ++ [call site off])).flatten ++
    restoreCode 96#64

set_option maxRecDepth 14000 in
theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFinalExponentiation.ARM64
