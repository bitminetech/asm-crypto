import Proofs.BlsSimpleSwu.ARMArguments
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)

open Crypto.Poly1305.ARM64 (addImm)
open Crypto.ARM64.Imported (addWithCarry64_add)

def compareSign := slice 584 600
private def getSign : Instr := addImm .x11 .sp 864
private def getRequested : Instr := .ldp .W64 false .x9 .x10 (.Offset .x11 0)
private def compare : Instr := .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0
private def sameSign : Instr := .bCond .EQ 0x10

private theorem code_shape : compareSign = [getSign, getRequested, compare, sameSign] := by decide +kernel

def signBranch (s : State) : Bool :=
  s.mem.read64 (s.sp + 864#64) == s.mem.read64 (s.sp + 872#64)

private theorem compare_flag (u v : BitVec 64) : (AddWithCarry64 u (~~~v) true).2.z = (u == v) := by
  change ((AddWithCarry64 u (~~~v) true).1 == 0#64) = _
  rw [Crypto.ARM64.Imported.addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

structure ComparedSign (s out : State) : Prop where
  pc : out.pc = s.pc + (if signBranch s then 28#64 else 16#64)
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  live : out.status = s.status
  output : out.readReg64 .x19 = s.readReg64 .x19
  input : out.readReg64 .x20 = s.readReg64 .x20
  table : out.readReg64 .x21 = s.readReg64 .x21

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem compare_sign (s : State)
    (readable : s.mem.canRead (s.sp + 864#64) 8 = true)
    (other : s.mem.canRead (s.sp + 872#64) 8 = true) :
    ComparedSign s (runDecoded compareSign s) := by
  rw [code_shape]
  constructor <;>
    simp (config := {decide := true}) [getSign, getRequested, compare, sameSign, runDecoded, execInstWithSvc,
      execLdp, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      Memory.readSized, MemWidth.bytes, readable, other, addImm, execAddSubImm, addWithCarry64_add,
      shiftVal, shift64, execAddSubShift, evalAddSub, ConditionHolds, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.setPState, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, compare_flag, BitVec.add_assoc, signBranch]
  all_goals split <;> simp_all

#print axioms compare_sign

end Crypto.BlsSimpleSwu.ARM64
