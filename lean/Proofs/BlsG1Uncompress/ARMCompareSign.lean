import Proofs.BlsG1Uncompress.ARMThroughSign
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64
open Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)

private def getSign : Instr := .ldr .W64 .X64 false .x9 (.Offset .sp 192)
private def getRequested : Instr := .bitfield .W32 .UBFM .x10 .x21 5 5
private def compare : Instr := .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0
private def sameSign : Instr := .bCond .EQ 0x30

private theorem code_shape : compareSign = [getSign, getRequested, compare, sameSign] := by decide +kernel
private theorem code_decoded : Checked 0x160 compareSign := by decide +kernel

def signBranch (s : State) : Bool :=
  s.mem.read64 (s.sp + 192#64) ==
    ((((s.readReg32 .x21).setWidth 64 >>> (5 : Nat)).setWidth 32).setWidth 64 &&& 1#64)

private theorem compare_flag (u v : Address) : (AddWithCarry64 u (~~~v) true).2.z = (u == v) := by
  change ((AddWithCarry64 u (~~~v) true).1 == 0#64) = _
  rw [Crypto.ARM64.Imported.addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

structure ComparedSign (s out : State) : Prop where
  pc : out.pc = s.pc + (if signBranch s then 60#64 else 16#64)
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  live : out.status = s.status
  input : out.readReg64 .x19 = s.readReg64 .x19
  output : out.readReg64 .x20 = s.readReg64 .x20
  header : out.readReg64 .x21 = s.readReg64 .x21

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem compare_sign (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 192#64) 8 = true) :
    ComparedSign s (runDecoded compareSign s) := by
  rw [code_shape]
  constructor <;>
    simp (config := {decide := true}) [getSign, getRequested, compare, sameSign, runDecoded, execInstWithSvc,
      execLdr, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      Memory.readSized, MemWidth.bytes, aligned, readable,
      execBitfield, evalBitfield, shiftVal, shift64, execAddSubShift, evalAddSub, ConditionHolds, State.readReg, State.writeReg,
      State.readReg64, State.readReg32, State.writeReg64, State.setPState,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, compare_flag, BitVec.add_assoc, signBranch]
  all_goals split <;> simp_all

theorem choose_sign {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s (CallSite.sign.offset + 4)) (ctx : Context base c.cpu s) :
    let out := runDecoded compareSign s
    ∃ events, LinkedExecution (imageAt base) s events out ∧
      Cursor base c.cpu out (if signBranch s then 0x19c else 0x170) ∧ out.mem = s.mem := by
  have aligned : s.spAligned = true := by
    change (s.sp &&& 15#64 == 0#64) = true
    rw [cur.stack, working_aligned c]
    rfl
  have readable : s.mem.canRead (s.sp + 192#64) 8 = true := by
    have grant := caller_region_read s.mem (signArea c.cpu) (local_valid c 1328 8 (by decide))
      (fun p h => ctx.read p (c.readFrame p (local_inside c 1328 8 (by decide) h)))
      0 8 (by change 0 + 8 ≤ 8; decide)
    rw [cur.stack, ← sign_base]
    change s.mem.canRead ((signArea c.cpu).base + 0#64) 8 = true at grant
    rwa [BitVec.add_zero] at grant
  have result := compare_sign s aligned readable
  obtain ⟨events, _, run⟩ := wrapper_segment code_decoded cur.pc (ctx.loaded .wrapper)
    (result.live.trans cur.live)
  refine ⟨events, run, ⟨?_, result.stack.trans cur.stack, result.input.trans cur.inputPointer,
    result.output.trans cur.outputPointer, result.header.trans cur.header,
    result.live.trans cur.live⟩, result.memory⟩
  rw [result.pc, cur.pc, BitVec.add_assoc]
  cases signBranch s <;> rfl

private theorem wire_sign (byte : BitVec 8) :
    (((((byte.zeroExtend 64).setWidth 32).setWidth 64 >>> (5 : Nat)).setWidth 32).setWidth 64 &&& 1#64) =
      BitVec.ofNat 64 (byte.getLsbD 5).toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fits
  by_cases one : i = 0
  · subst i
    cases bit : byte.getLsbD 5 <;> simp [bit]
    exact bit
  · cases bit : byte[5] <;> simp [one, bit]

theorem sign_branch_value {base : Address} {origin s : State}
    (cur : Cursor base origin s (CallSite.sign.offset + 4)) (root : Nat)
    (sign : s.mem.read64 (signArea origin).base = BlsFpSignBit.reference (EthLib.Base.ByteOrder.toLE 48 root)) :
    signBranch s =
      (BlsFpSignBit.reference (EthLib.Base.ByteOrder.toLE 48 root) ==
        BitVec.ofNat 64 ((wireHeader origin).getLsbD 5).toNat) := by
  unfold signBranch
  have header : s.readReg32 .x21 = ((wireHeader origin).zeroExtend 64).setWidth 32 := by
    change (s.readReg64 .x21).setWidth 32 = _
    rw [cur.header]
    rfl
  rw [cur.stack, ← sign_base, sign, header, wire_sign]

end Crypto.BlsG1Uncompress.ARM64
