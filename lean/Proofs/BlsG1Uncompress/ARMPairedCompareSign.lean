import Proofs.BlsG1Uncompress.ARMCompareSign
import Proofs.BlsG1Uncompress.ARMDispatchTrace

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def signCompareEvents (pc sp : Address) (matched : Bool) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, sp + 192#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
   ⟨pc + 12#64, pc + (if matched then 60#64 else 16#64), sp, sp, []⟩]

private theorem compare_flag (u v : Address) : (AddWithCarry64 u (~~~v) true).2.z = (u == v) := by
  change ((AddWithCarry64 u (~~~v) true).1 == 0#64) = _
  rw [Crypto.ARM64.Imported.addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem sign_compare_events (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 192#64) 8 = true) :
    decodedEvents compareSign s = signCompareEvents s.pc s.sp (signBranch s) := by
  have shape : compareSign = [.ldr .W64 .X64 false .x9 (.Offset .sp 192),
      .bitfield .W32 .UBFM .x10 .x21 5 5, .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,
      .bCond .EQ 0x30] := by decide +kernel
  rw [shape]
  simp (config := {decide := true}) [signCompareEvents, decodedEvents, instructionObservation,
    dataAccesses, runDecoded, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    AddrMode.baseReg, checkRegSPAligned, Memory.readSized, MemWidth.bytes, aligned, readable,
    execBitfield, evalBitfield, shiftVal, shift64, execAddSubShift, evalAddSub, ConditionHolds,
    State.readReg, State.writeReg, State.readReg64, State.readReg32, State.writeReg64,
    State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, signBranch,
    BitVec.add_assoc, compare_flag]
  all_goals split <;> simp_all

theorem choose_sign_traced {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s (CallSite.sign.offset + 4)) (ctx : Context base c.cpu s) :
    let out := runDecoded compareSign s
    Crypto.ARM64.Linked.LinkedExecution (imageAt base) s
      (signCompareEvents s.pc s.sp (signBranch s)) out ∧
      Cursor base c.cpu out (if signBranch s then 0x19c else 0x170) ∧ out.mem = s.mem := by
  have aligned : s.spAligned = true := by
    change (s.sp &&& 15#64 == 0#64) = true
    rw [cur.stack, working_aligned c]
    rfl
  have readable : s.mem.canRead (s.sp + 192#64) 8 = true := by
    have grant := Crypto.ARM64.Imported.caller_region_read s.mem (signArea c.cpu)
      (local_valid c 1328 8 (by decide))
      (fun p h => ctx.read p (c.readFrame p (local_inside c 1328 8 (by decide) h)))
      0 8 (by change 0 + 8 ≤ 8; decide)
    rw [cur.stack, ← sign_base]
    change s.mem.canRead ((signArea c.cpu).base + 0#64) 8 = true at grant
    rwa [BitVec.add_zero] at grant
  have result := compare_sign s aligned readable
  have checked : Checked 0x160 compareSign := by decide +kernel
  obtain ⟨events, replay, run⟩ := wrapper_segment checked cur.pc (ctx.loaded .wrapper)
    (result.live.trans cur.live)
  have seen := (Crypto.BlsG2Neg.ARM64.replay_observes replay).trans (sign_compare_events s aligned readable)
  rw [seen] at run
  refine ⟨run, ⟨?_, result.stack.trans cur.stack, result.input.trans cur.inputPointer,
    result.output.trans cur.outputPointer, result.header.trans cur.header,
    result.live.trans cur.live⟩, result.memory⟩
  rw [result.pc, cur.pc, BitVec.add_assoc]
  cases signBranch s <;> rfl

theorem paired_sign_compare {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : State} {x : Crypto.BlsFpNeg.FieldElement} {root : Nat}
    (sa : ThroughSign base a.cpu s x root) (sb : ThroughSign base b.cpu t x root) :
    ∃ events, events.length = 4 ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) s events (runDecoded compareSign s) ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) t events (runDecoded compareSign t) ∧
      signBranch s = signBranch t ∧
      Cursor base a.cpu (runDecoded compareSign s) (if signBranch s then 0x19c else 0x170) ∧
      Cursor base b.cpu (runDecoded compareSign t) (if signBranch t then 0x19c else 0x170) ∧
      (runDecoded compareSign s).mem = s.mem ∧ (runDecoded compareSign t).mem = t.mem := by
  have branch : signBranch s = signBranch t := by
    rw [sign_branch_value sa.cursor root sa.value, sign_branch_value sb.cursor root sb.value,
      same_wire_header same]
  have first := choose_sign_traced a sa.cursor sa.context
  have second := choose_sign_traced b sb.cursor sb.context
  have trace : signCompareEvents s.pc s.sp (signBranch s) = signCompareEvents t.pc t.sp (signBranch t) := by
    rw [sa.cursor.pc, sb.cursor.pc, sa.cursor.stack, sb.cursor.stack, branch,
      show workingStack a.cpu = workingStack b.cpu from congrArg (· - 304#64) same.stack]
  refine ⟨_, rfl, first.1, trace.symm ▸ second.1, branch, first.2.1, second.2.1, first.2.2, second.2.2⟩

end Crypto.BlsG1Uncompress.ARM64
