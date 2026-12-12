import Proofs.Ed25519Hash.ARM64Decode
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.Ed25519.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def wrapperEnter : List Instr :=
  [.stp .W64 .x29 .x30 (.PreIndex .sp (-32#64)),
    .addSubImm .W64 .ADD .x29 .sp 0#12 false,
    .stp .W64 .x19 .x20 (.Offset .sp 16#64),
    .addSubImm .W64 .SUB .sp .sp 304#12 false]

def wrapperHeader : List Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x3 .LSL 0,
    .logicalShift .W64 .ORR .x20 .xzr .x2 .LSL 0,
    .ldr .W64 .X64 false .x2 (.Offset .x1 0),
    .moveWide .W64 .MOVZ .x9 88#16 0, .moveWide .W64 .MOVZ .x10 24#16 0,
    .stp .W64 .x9 .x10 (.Offset .sp 208#64),
    .str .X64 .x2 (.Offset .sp 224#64),
    .addSubImm .W64 .ADD .x11 .sp 232#12 false]

def copyBody : List Instr :=
  [.ldr .W64 .X64 false .x9 (.PostIndex .x0 8#64), .str .X64 .x9 (.PostIndex .x11 8#64),
    .addSubImm .W64 .SUBS .x2 .x2 8#12 false, .bCond .NE (-12#64)]

def initArgs : List Instr := [.addSubImm .W64 .ADD .x0 .sp 0#12 false]

def prefixArgs : List Instr := initArgs ++ [.addSubImm .W64 .ADD .x1 .sp 208#12 false]

def messageArgs : List Instr := initArgs ++ [.logicalShift .W64 .ORR .x1 .xzr .x20 .LSL 0]

def finalArgs : List Instr := initArgs ++ [.logicalShift .W64 .ORR .x1 .xzr .x19 .LSL 0]

def wrapperReturn : List Instr :=
  [.addSubImm .W64 .ADD .sp .sp 304#12 false, .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
    .ldp .W64 false .x29 .x30 (.PostIndex .sp 32#64), .ret .x30]

theorem wrapper_decodes (profile : LinkProfile) :
    checkStraightLine (linkedProgram profile) 0 wrapperEnter = true ∧
    checkStraightLine (linkedProgram profile) 16 wrapperHeader = true ∧
    checkStraightLine (linkedProgram profile) 48 copyBody = true ∧
    checkStraightLine (linkedProgram profile) 64 initArgs = true ∧
    checkStraightLine (linkedProgram profile) 72 prefixArgs = true ∧
    checkStraightLine (linkedProgram profile) 84 messageArgs = true ∧
    checkStraightLine (linkedProgram profile) 96 finalArgs = true ∧
    checkStraightLine (linkedProgram profile) 108 wrapperReturn = true := by
  cases profile <;> decide +kernel

structure HeaderGrants (s : State) : Prop where
  aligned : s.spAligned = true
  count : s.mem.canRead (s.readReg64 .x1) 8 = true
  size : s.mem.canWrite (s.sp + 208#64) 8 = true
  offset : s.mem.canWrite (s.sp + 216#64) 8 = true
  length : s.mem.canWrite (s.sp + 224#64) 8 = true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem header_effect (s : State) (grant : HeaderGrants s) :
    let out := runDecoded wrapperHeader s
    let length := s.mem.read64 (s.readReg64 .x1)
    out.pc = s.pc + 32#64 ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x2 = length ∧
      out.readReg64 .x11 = s.sp + 232#64 ∧
      out.readReg64 .x19 = s.readReg64 .x3 ∧ out.readReg64 .x20 = s.readReg64 .x2 ∧
      out.mem = ((s.mem.write64 (s.sp + 208#64) 88#64).write64 (s.sp + 216#64) 24#64).write64
        (s.sp + 224#64) length := by
  have aligned := grant.aligned
  unfold State.spAligned at aligned
  have count := grant.count
  change s.mem.canRead (s.regs.regs 1#5) 8 = true at count
  have size := grant.size
  have offset := grant.offset
  have length := grant.length
  simp (config := {decide := true}) [wrapperHeader, runDecoded, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, execMoveWide, execLdr, execStp, execStr, evalAddrMode, State.spAligned,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, State.setMem, RegFile.read, RegFile.write, Memory.writeSized,
    Memory.readSized, execAddSubImm, evalAddSub, addWithCarry64_add, aligned, count, size, offset, length,
    BitVec.add_assoc]

structure WordGrants (s : State) : Prop where
  source : s.mem.canRead (s.readReg64 .x0) 8 = true
  dest : s.mem.canWrite (s.readReg64 .x11) 8 = true

structure WordView (s out : State) : Prop where
  memory : out.mem = s.mem.write64 (s.readReg64 .x11) (s.mem.read64 (s.readReg64 .x0))
  pc : out.pc = if s.readReg64 .x2 = 8#64 then s.pc + 16#64 else s.pc
  stack : out.sp = s.sp
  status : out.status = s.status
  source : out.readReg64 .x0 = s.readReg64 .x0 + 8#64
  dest : out.readReg64 .x11 = s.readReg64 .x11 + 8#64
  count : out.readReg64 .x2 = s.readReg64 .x2 - 8#64
  message : out.readReg64 .x20 = s.readReg64 .x20
  output : out.readReg64 .x19 = s.readReg64 .x19

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem copyWord_effect (s : State) (grants : WordGrants s) :
    WordView s (runDecoded copyBody s) := by
  have r : s.mem.canRead (s.regs.regs 0#5) 8 = true := grants.source
  have w : s.mem.canWrite (s.regs.regs 11#5) 8 = true := grants.dest
  have sub := Crypto.ARM64.Imported.addWithCarry64_sub (s.regs.regs 2#5) 8#64
  change (AddWithCarry64 (s.regs.regs 2#5) 18446744073709551607#64 true).1 = _ at sub
  have taken : ConditionHolds .NE (AddWithCarry64 (s.regs.regs 2#5) 18446744073709551607#64 true).2 =
      Bool.not (s.regs.regs 2#5 - 8#64 == 0#64) := by
    change Bool.not ((AddWithCarry64 (s.regs.regs 2#5) 18446744073709551607#64 true).1 == 0#64) = _
    rw [sub]
  have test : s.regs.regs 2#5 - 8#64 = 0#64 ↔ s.regs.regs 2#5 = 8#64 := by bv_omega
  by_cases empty : s.regs.regs 2#5 = 8#64 <;> constructor <;>
    simp (config := {decide := true}) [copyBody, runDecoded, execInstWithSvc, execLdr, execStr,
      execAddSubImm, evalAddSub, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setMem,
      State.setPC, State.setPState, RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized,
      BitVec.add_assoc, r, w, sub, taken, test, empty]

end Crypto.Ed25519.Hash.ARM64
