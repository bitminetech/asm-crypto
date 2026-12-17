import Proofs.KzgProofImpl.ARMArgPath
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

theorem header_public (h : Running c s) (g : Running d t) (same : Public c d)
    (a : Initialized c.entry s) (b : Initialized d.entry t)
    (p : s.pc = c.base + 68#64) (q : t.pc = d.base + 68#64) :
    decodedEvents header s = decodedEvents header t ∧ (decodedEvents header s).length ≤ 20 := by
  have pc : s.pc = t.pc := by rw [p,q,same.base]
  have sp : s.sp = t.sp := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.readReg64 .x22 = t.readReg64 .x22 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  have addr : s.readReg64 .x2 = t.readReg64 .x2 := by
    rw [show s.readReg64 .x2 = c.req.length.base from a.third,show t.readReg64 .x2 = d.req.length.base from b.third,same.req]
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x22,Reg.x2] at addr
  have scap : s.mem.canWrite (s.readReg64 .x2) 8 = true := by rw [show s.readReg64 .x2 = c.req.length.base from a.third];exact h.grant_length
  have tcap : t.mem.canWrite (t.readReg64 .x2) 8 = true := by rw [show t.readReg64 .x2 = d.req.length.base from b.third];exact g.grant_length
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x22,Reg.x2] at scap tcap
  rw [addr] at scap
  simp (config := {decide := true,maxSteps := 1000000}) [header,setupOps,decodedEvents,instructionObservation,dataAccesses,runDecoded,execInstWithSvc,execLogicalShift,execAddSubShift,
    addWithCarry64_add,execAddSubImm,evalAddSub,evalLogical,shiftVal,shift64,
    execMoveWide,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.setMem,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,
    Reg.x10,Reg.x19,Reg.x22,Reg.x23,Reg.x24,Reg.xzr,BitVec.add_assoc,pc,sp,scap,tcap,addr]
  all_goals repeat first | rfl | constructor

theorem domainArgs_public (h : Running c s) (g : Running d t) (same : Public c d)
    (p : s.pc = c.base + 80#64) (q : t.pc = d.base + 80#64) :
    decodedEvents domainArgs s = decodedEvents domainArgs t ∧ (decodedEvents domainArgs s).length ≤ 20 := by
  have pc : s.pc = t.pc := by rw [p,q,same.base]
  have sp : s.sp = t.sp := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.readReg64 .x22 = t.readReg64 .x22 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  simp (config := {decide := true,maxSteps := 1000000}) [domainArgs_bytes,domainArgsOps,decodedEvents,instructionObservation,dataAccesses,runDecoded,execInstWithSvc,execLogicalShift,execAddSubShift,
    addWithCarry64_add,execAddSubImm,evalAddSub,evalLogical,shiftVal,shift64,
    execMoveWide,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.setMem,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,
    Reg.x10,Reg.x19,Reg.x22,Reg.x23,Reg.x24,Reg.xzr,BitVec.add_assoc,pc,sp,work]
  all_goals repeat first | rfl | constructor

theorem hitArgs_public (h : Running c s) (g : Running d t) (same : Public c d)
    (p : s.pc = c.base + 220#64) (q : t.pc = d.base + 220#64) :
    decodedEvents hitArgs s = decodedEvents hitArgs t ∧ (decodedEvents hitArgs s).length ≤ 20 := by
  have pc : s.pc = t.pc := by rw [p,q,same.base]
  have sp : s.sp = t.sp := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.readReg64 .x22 = t.readReg64 .x22 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x22,Reg.x2] at work
  have scap : s.mem.canWrite (s.readReg64 .x22 + 655360#64) 8 = true := by rw [h.regs.work];exact h.grant_length
  have tcap : t.mem.canWrite (t.readReg64 .x22 + 655360#64) 8 = true := by rw [g.regs.work];exact g.grant_length
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x22,Reg.x2] at scap tcap
  rw [work] at scap
  simp (config := {decide := true,maxSteps := 1000000}) [hitArgs_bytes,hitArgsOps,decodedEvents,instructionObservation,dataAccesses,runDecoded,execInstWithSvc,execLogicalShift,execAddSubShift,
    addWithCarry64_add,execAddSubImm,evalAddSub,evalLogical,shiftVal,shift64,
    execMoveWide,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.setMem,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,
    Reg.x10,Reg.x19,Reg.x22,Reg.x23,Reg.x24,Reg.xzr,BitVec.add_assoc,pc,sp,scap,tcap,work]
  all_goals repeat first | rfl | constructor

theorem linearArgs_public (h : Running c s) (g : Running d t) (same : Public c d)
    (p : s.pc = c.base + 292#64) (q : t.pc = d.base + 292#64) :
    decodedEvents linearArgs s = decodedEvents linearArgs t ∧ (decodedEvents linearArgs s).length ≤ 20 := by
  have pc : s.pc = t.pc := by rw [p,q,same.base]
  have sp : s.sp = t.sp := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.readReg64 .x22 = t.readReg64 .x22 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x22,Reg.x2] at work
  have cap := h.grant_length
  change s.mem.canWrite ((c.entry.readReg64 .x3) + 655360#64) 8 = true at cap
  have wk : s.readReg64 .x22 = c.entry.readReg64 .x3 := h.regs.work
  rw [← wk] at cap
  have more := h.grant_arena
  change s.mem.canWrite (c.entry.readReg64 .x3 + 655368#64) 8 = true at more
  rw [← wk] at more
  have right : t.mem.canWrite (t.readReg64 .x22 + 655360#64) 8 = true := by rw [g.regs.work];exact g.grant_length
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x22,Reg.x2] at cap right
  rw [work] at cap
  have scap : s.mem.canWrite (s.readReg64 .x22 + 655368#64) 8 = true := by rw [h.regs.work];exact h.grant_arena
  have tcap : t.mem.canWrite (t.readReg64 .x22 + 655368#64) 8 = true := by rw [g.regs.work];exact g.grant_arena
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x22,Reg.x2] at scap tcap
  rw [work] at scap
  simp (config := {decide := true,maxSteps := 1000000}) [linearArgs_bytes,linearArgsOps,decodedEvents,instructionObservation,dataAccesses,runDecoded,execInstWithSvc,execLogicalShift,execAddSubShift,
    addWithCarry64_add,execAddSubImm,evalAddSub,evalLogical,shiftVal,shift64,
    execMoveWide,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.setMem,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,
    Reg.x10,Reg.x19,Reg.x22,Reg.x23,Reg.x24,Reg.xzr,BitVec.add_assoc,pc,sp,scap,tcap,work,cap,right]
  all_goals repeat first | rfl | constructor

end Crypto.Kzg.ProofImpl.ARM64
