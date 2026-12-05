import Proofs.BlsFp2Sgn0.ARMCode
import Proofs.BlsFp2Sgn0.Arithmetic
import Proofs.BlsFpMul.ARMCorrections
import Proofs.BlsFpNeg.ARM64Serial

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

def prepared (s : State) := runDecoded beforeSecond s

structure Prepared (s t : State) : Prop where
  lowParity : t.readReg64 .x21 = parityBit (readWords s.mem s.sp)
  lowZero : t.readReg64 .x22 = zeroBit (readWords s.mem s.sp)
  scratch : t.readReg64 .x0 = s.sp
  input : t.readReg64 .x1 = s.readReg64 .x20 + 48#64
  output : t.readReg64 .x19 = s.readReg64 .x19
  keptInput : t.readReg64 .x20 = s.readReg64 .x20
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = s.pc + 68#64

private theorem zero_cmp (w : BitVec 64) :
    (Arm64.AddWithCarry64 w 18446744073709551615#64 true).2.z = (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by bv_kernel
  simp [Arm64.AddWithCarry64, same]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8500000 in
theorem prepare_effect (s : State) (aligned : s.spAligned = true) (reads : TableReads s.mem s.sp) :
    Prepared s (prepared s) := by
  have a := reads.first
  have b := reads.second
  have c := reads.third
  have d := reads.fourth
  have e := reads.fifth
  have f := reads.sixth
  simp only [State.spAligned] at aligned
  constructor <;>
    simp (config := {decide := true}) [prepared, beforeSecond, arguments, foldPair, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdr,
      Arm64.execLdp, Arm64.execLogicalShift, Arm64.execLogicalImm, Arm64.execCondSelect, Arm64.ConditionHolds,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, State.spAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, State.setPState,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
      Arm64.Reg.xzr, readWords, Words.orReduce, parityBit, zeroBit, addWithCarry64_add, zero_cmp,
      BitVec.add_assoc, BitVec.or_assoc, aligned, a, b, c, d, e, f]
  split <;> split <;> first | rfl | tauto

structure Emitted (s t : State) : Prop where
  result : t.mem = s.mem.write64 (s.readReg64 .x19)
    (s.readReg64 .x21 ||| (s.mem.read64 s.sp &&& s.readReg64 .x22))
  stack : t.sp = s.sp
  status : t.status = s.status
  pc : t.pc = s.pc + 16#64

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem emit_effect (s : State) (aligned : s.spAligned = true) (read : s.mem.canRead s.sp 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x19) 8 = true) : Emitted s (runDecoded emit s) := by
  simp only [State.spAligned] at aligned
  simp (config := {decide := true}) only [State.readReg64, State.readReg, Arm64.Reg.x19,
    Arm64.RegFile.read, BitVec.reduceBEq, if_false] at write
  constructor <;> simp (config := {decide := true}) [emit, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
    Arm64.execStr, Arm64.execLogicalShift, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    State.spAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, State.setMem, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.advancePC, State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x9, Arm64.Reg.x19, Arm64.Reg.x21, Arm64.Reg.x22, BitVec.or_comm, BitVec.add_assoc, read, write, aligned]

end Crypto.BlsFp2Sgn0.ARM64
