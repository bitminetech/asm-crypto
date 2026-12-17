import Proofs.BlsG2Uncompress.ARMEntry
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)

private def getSign : Instr := .ldr .W64 .X64 false .x9 (.Offset .sp 384)
private def getRequested : Instr := .bitfield .W32 .UBFM .x10 .x21 5 5
private def compare : Instr := .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0
private def sameSign : Instr := .bCond .EQ 0x10

private theorem code_shape : compareSign = [getSign, getRequested, compare, sameSign] := by decide +kernel

def signBranch (s : State) : Bool :=
  s.mem.read64 (s.sp + 384#64) ==
    ((((s.readReg32 .x21).setWidth 64 >>> (5 : Nat)).setWidth 32).setWidth 64 &&& 1#64)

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
  input : out.readReg64 .x19 = s.readReg64 .x19
  output : out.readReg64 .x20 = s.readReg64 .x20
  header : out.readReg64 .x21 = s.readReg64 .x21

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem compare_sign (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 384#64) 8 = true) :
    ComparedSign s (runDecoded compareSign s) := by
  rw [code_shape]
  constructor <;>
    simp (config := {decide := true}) [getSign, getRequested, compare, sameSign, runDecoded, execInstWithSvc,
      execLdr, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      Memory.readSized, MemWidth.bytes, aligned, readable,
      execBitfield, evalBitfield, shiftVal, shift64, execAddSubShift, evalAddSub, ConditionHolds, State.readReg, State.writeReg,
      State.readReg64, State.readReg32, State.writeReg64, State.setPState,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, compare_flag, BitVec.add_assoc, signBranch,
      show BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1) = 1#64 from rfl]
  all_goals split <;> simp_all

#print axioms compare_sign

end Crypto.BlsG2Uncompress.ARM64
