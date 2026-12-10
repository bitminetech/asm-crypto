import Proofs.ModularAdd.ARMAdd
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Ed25519.ScalarAdd.ARM64

open Crypto.P256.ModAdd Crypto.P256.ModAdd.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords)

def readLimbs (m : Arm64.Memory) (p : Word) : Words :=
  ⟨m.read64 p, m.read64 (p + 8#64), m.read64 (p + 16#64), m.read64 (p + 24#64)⟩

def armInputs : List Arm64.Instr :=
  [.ldp .W64 false .x4 .x5 (.Offset .x0 0),
   .ldp .W64 false .x6 .x7 (.Offset .x0 16),
   .ldp .W64 false .x8 .x9 (.Offset .x1 0),
   .ldp .W64 false .x10 .x11 (.Offset .x1 16)]

def armModulus : List Arm64.Instr :=
  [.ldp .W64 false .x8 .x9 (.Offset .x2 0),
   .ldp .W64 false .x10 .x11 (.Offset .x2 16)]

def armFinish : List Arm64.Instr :=
  [.stp .W64 .x4 .x5 (.Offset .x3 0),
   .stp .W64 .x6 .x7 (.Offset .x3 16),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

structure ReadBlock (m : Arm64.Memory) (p : Word) : Prop where
  first : m.canRead p 8 = true
  second : m.canRead (p + 8#64) 8 = true
  third : m.canRead (p + 16#64) 8 = true
  fourth : m.canRead (p + 24#64) 8 = true

structure WriteBlock (m : Arm64.Memory) (p : Word) : Prop where
  first : m.canWrite p 8 = true
  second : m.canWrite (p + 8#64) 8 = true
  third : m.canWrite (p + 16#64) 8 = true
  fourth : m.canWrite (p + 24#64) 8 = true

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem load_inputs (s : Arm64.State)
    (left : ReadBlock s.mem (s.readReg64 .x0)) (right : ReadBlock s.mem (s.readReg64 .x1)) :
    let out := runDecoded armInputs s
    lowRegs out = readLimbs s.mem (s.readReg64 .x0) ∧
    highRegs out = readLimbs s.mem (s.readReg64 .x1) ∧ out.mem = s.mem ∧ out.status = s.status ∧
    out.sp = s.sp := by
  simp (config := {decide := true}) [armInputs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, trace_read_write_reg64,
    lowRegs, highRegs, readLimbs, BitVec.truncate_eq_setWidth, BitVec.add_assoc,
    left.first, left.second, left.third, left.fourth, right.first, right.second, right.third, right.fourth]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem load_modulus (s : Arm64.State) (read : ReadBlock s.mem (s.readReg64 .x2)) :
    let out := runDecoded armModulus s
    lowRegs out = lowRegs s ∧ highRegs out = readLimbs s.mem (s.readReg64 .x2) ∧
    out.readReg64 .x12 = s.readReg64 .x12 ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [armModulus, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.Reg.x2, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, trace_read_write_reg64,
    lowRegs, highRegs, readLimbs, BitVec.truncate_eq_setWidth, BitVec.add_assoc,
    read.first, read.second, read.third, read.fourth]

def wordAt (w : Words) (i : Nat) : Word :=
  match i with
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

def writeLimbs (m : Arm64.Memory) (p : Word) (w : Words) : Arm64.Memory :=
  writeWords m p (wordAt w) 4

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem finish_effect (s : Arm64.State) (write : WriteBlock s.mem (s.readReg64 .x3)) :
    let out := runDecoded armFinish s
    out.mem = writeLimbs s.mem (s.readReg64 .x3) (lowRegs s) ∧ out.status = s.status ∧
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0 := by
  simp (config := {decide := true}) [armFinish, runDecoded, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.State.writeReg, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.State.readReg,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    writeLimbs, writeWords, wordAt, lowRegs, BitVec.add_assoc,
    write.first, write.second, write.third, write.fourth]

end Crypto.Ed25519.ScalarAdd.ARM64
