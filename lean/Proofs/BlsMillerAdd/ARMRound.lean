import Proofs.BlsMillerAdd.ARMCode
import Proofs.BlsFp12Conjugate.ARMCopyStep

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

namespace Crypto.BlsMillerAdd.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)

def subOne : Instr := .addSubImm .W64 .SUBS .x13 .x13 1 false

private theorem back_edge (s : State) (d : BitVec 64) :
    runDecoded [.bCond .NE d] s =
    s.setPC (s.pc + if s.pstate.z then 4#64 else d) := by
  cases h : s.pstate.z <;> simp [runDecoded,execInstWithSvc,ConditionHolds,h,State.advancePC,State.setPC]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem copy_pair (s : Arm64.State)
    (readLow : s.mem.canRead (pairSource s) 8 = true)
    (readHigh : s.mem.canRead (pairSource s + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (pairTarget s) 8 = true)
    (writeHigh : s.mem.canWrite (pairTarget s + 8#64) 8 = true) :
    let out := runDecoded copyPair s
    out.mem = (s.mem.write64 (pairTarget s) (s.mem.read64 (pairSource s))).write64
      (pairTarget s + 8#64) (s.mem.read64 (pairSource s + 8#64)) ∧
    pairSource out = pairSource s + 16#64 ∧ pairTarget out = pairTarget s + 16#64 ∧
    out.pc = s.pc + 8#64 ∧ out.status = s.status ∧ out.sp = s.sp ∧
    out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
    out.readReg64 .x22 = s.readReg64 .x22 ∧ out.readReg64 .x23 = s.readReg64 .x23 ∧
    out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x13 = s.readReg64 .x13 := by
  simp (config := {decide := true}) [pairSource, pairTarget, Arm64.State.readReg64, Arm64.RegFile.read] at readLow readHigh writeLow writeHigh
  simp (config := {decide := true}) [copyPair, pairSource, pairTarget, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.Reg.x11, Arm64.Reg.x12, BitVec.add_assoc,
    readLow, readHigh, writeLow, writeHigh]


theorem lower_count (s : State) :
    let t := runDecoded [subOne] s
    t.readReg64 .x13 = s.readReg64 .x13 - 1#64 ∧
    pairSource t = pairSource s ∧ pairTarget t = pairTarget s ∧
    t.pc = s.pc + 4#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧ t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.pstate.z = (s.readReg64 .x13 - 1#64 == 0#64) := by
  simp (config := {decide := true}) [subOne,pairSource,pairTarget,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,State.setPState,RegFile.read,
    RegFile.write]
  simp [AddWithCarry64,BitVec.truncate_eq_setWidth,BitVec.setWidth_add]
  bv_kernel

theorem pair_step (s : Arm64.State)
    (readLow : s.mem.canRead (pairSource s) 8 = true)
    (readHigh : s.mem.canRead (pairSource s + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (pairTarget s) 8 = true)
    (writeHigh : s.mem.canWrite (pairTarget s + 8#64) 8 = true) :
    let out := runDecoded copyCycle s
    out.mem = (s.mem.write64 (pairTarget s) (s.mem.read64 (pairSource s))).write64
      (pairTarget s + 8#64) (s.mem.read64 (pairSource s + 8#64)) ∧
    pairSource out = pairSource s + 16#64 ∧ pairTarget out = pairTarget s + 16#64 ∧
    out.pc = (if s.readReg64 .x13 = 1#64 then s.pc + 16#64 else s.pc) ∧ out.status = s.status ∧ out.sp = s.sp ∧
    out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
    out.readReg64 .x22 = s.readReg64 .x22 ∧ out.readReg64 .x23 = s.readReg64 .x23 ∧
    out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x13 = s.readReg64 .x13 - 1#64 := by
  let u := runDecoded copyPair s
  obtain ⟨mem,src,dst,pc,live,sp,out,key,count,work,line,i⟩ := copy_pair s readLow readHigh writeLow writeHigh
  obtain ⟨i',src',dst',pc',sp',mem',live',out',key',count',work',line',flag⟩ := lower_count u
  have shape : copyCycle = copyPair ++ ([subOne] ++ [.bCond .NE (-12#64)]) := rfl
  rw [shape,run_append,run_append,back_edge]
  refine ⟨mem'.trans mem,src'.trans src,dst'.trans dst,?_,live'.trans live,sp'.trans sp,
    out'.trans out,key'.trans key,count'.trans count, work'.trans work, line'.trans line,
    i'.trans (congrArg (· - 1#64) i)⟩
  have reg : u.readReg64 .x13 = s.readReg64 .x13 := i
  have pos : u.pc = s.pc + 8#64 := pc
  change (runDecoded [subOne] u).pc + (if (runDecoded [subOne] u).pstate.z then 4#64 else -12#64) = _
  rw [pc',pos,flag,reg]
  have zero (x : BitVec 64) : x - 1#64 = 0#64 ↔ x = 1#64 := by bv_omega
  simp only [beq_iff_eq,zero]
  split <;> bv_omega

#print axioms copy_pair
#print axioms lower_count
#print axioms pair_step

end Crypto.BlsMillerAdd.ARM64
