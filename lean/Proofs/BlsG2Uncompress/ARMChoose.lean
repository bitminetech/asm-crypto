import Proofs.BlsG2Uncompress.ARMThroughSign
import Proofs.BlsG2Uncompress.ARMCompareSign
import Proofs.BlsG2Uncompress.ARMDispatchTrace

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def signCompareEvents (pc sp : Address) (matched : Bool) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, sp + 384#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
   ⟨pc + 12#64, pc + (if matched then 28#64 else 16#64), sp, sp, []⟩]

private theorem compare_flag (u v : Address) : (AddWithCarry64 u (~~~v) true).2.z = (u == v) := by
  change ((AddWithCarry64 u (~~~v) true).1 == 0#64) = _
  rw [Crypto.ARM64.Imported.addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem sign_compare_events (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 384#64) 8 = true) :
    decodedEvents compareSign s = signCompareEvents s.pc s.sp (signBranch s) := by
  have shape : compareSign = [.ldr .W64 .X64 false .x9 (.Offset .sp 384),
      .bitfield .W32 .UBFM .x10 .x21 5 5, .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,
      .bCond .EQ 0x10] := by decide +kernel
  rw [shape]
  simp (config := {decide := true}) [signCompareEvents, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    AddrMode.baseReg, checkRegSPAligned, Memory.readSized, MemWidth.bytes, aligned, readable,
    execBitfield, evalBitfield, shiftVal, shift64, execAddSubShift, evalAddSub, ConditionHolds,
    State.readReg, State.writeReg, State.readReg64, State.readReg32, State.writeReg64,
    State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, signBranch,
    BitVec.add_assoc, compare_flag]
  all_goals split <;> simp_all

theorem choose_sign_traced {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0x2b0) (ctx : Context base c.cpu s) :
    let out := runDecoded compareSign s
    Crypto.ARM64.Linked.LinkedExecution (imageAt base) s
      (signCompareEvents s.pc s.sp (signBranch s)) out ∧
      Cursor base c.cpu out (if signBranch s then 0x2cc else 0x2c0) ∧ out.mem = s.mem := by
  have aligned : s.spAligned = true := by
    change (s.sp &&& 15#64 == 0#64) = true
    rw [cur.stack, working_aligned c]
    rfl
  have readable : s.mem.canRead (s.sp + 384#64) 8 = true := by
    have grant := Crypto.ARM64.Imported.caller_region_read s.mem (signArea c.cpu)
      (local_valid c 1712 8 (by decide))
      (fun p h => ctx.read p (c.readFrame p (local_inside c 1712 8 (by decide) h)))
      0 8 (by change 0 + 8 ≤ 8; decide)
    rw [cur.stack, ← sign_base]
    change s.mem.canRead ((signArea c.cpu).base + 0#64) 8 = true at grant
    rwa [BitVec.add_zero] at grant
  have result := compare_sign s aligned readable
  have checked := compare_sign_checked
  obtain ⟨events, replay, run⟩ := wrapper_segment checked cur.pc (ctx.loaded .wrapper)
    (result.live.trans cur.live)
  have seen := (Crypto.BlsG2Neg.ARM64.replay_observes replay).trans (sign_compare_events s aligned readable)
  rw [seen] at run
  refine ⟨run, ⟨?_, result.stack.trans cur.stack, result.input.trans cur.inputPointer,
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


set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private theorem requested_sign : ∀ h : BitVec 8,
    BitVec.ofNat 64 (h.getLsbD 5).toNat = signWord (UInt8.ofBitVec h) := by decide +kernel

def matchSign (origin : State) (y : Nat × Nat) : Bool :=
  BlsFp2SignBit.reference (packed y).c0 (packed y).c1 == signWord (UInt8.ofBitVec (wireHeader origin))

theorem sign_branch_value {base : Address} {origin s : State}
    (cur : Cursor base origin s 0x2b0) (y : Nat × Nat)
    (sign : s.mem.read64 (signArea origin).base = BlsFp2SignBit.reference (packed y).c0 (packed y).c1) :
    signBranch s = matchSign origin y := by
  have header : s.readReg32 .x21 = ((wireHeader origin).zeroExtend 64).setWidth 32 := by
    change (s.readReg64 .x21).setWidth 32 = _
    rw [cur.header]
    rfl
  rw [signBranch, cur.stack, ← sign_base, sign, header, wire_sign, requested_sign, matchSign]

#print axioms sign_compare_events
#print axioms choose_sign_traced
#print axioms sign_branch_value

end Crypto.BlsG2Uncompress.ARM64
