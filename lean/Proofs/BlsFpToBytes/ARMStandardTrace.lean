import Proofs.BlsFpToBytes.ARMStandardResult
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpToBytes.ARM64.StandardCall

open Arm64 (State Instr)
open Crypto.BlsFpToBytes.Standard
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode save_code_events frameEnterEvents
  enteredState enter_code restoreState)
open Crypto.BlsFpNeg (Words)

def SamePublic {base : Word} (a b : Invocation base) : Prop :=
  a.cpu.sp = b.cpu.sp ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

private def setupEvents (pc stack : Word) : List InstructionObservation :=
  let next := stack - 48#64
  [⟨pc, pc + 4#64, stack, next, []⟩,
   ⟨pc + 4#64, pc + 8#64, next, next, []⟩,
   ⟨pc + 8#64, pc + 12#64, next, next, []⟩,
   ⟨pc + 12#64, pc + 16#64, next, next, []⟩]

private theorem setup_events (s : State) :
    decodedEvents [.addSubImm .W64 .SUB .sp .sp 48 false,
      .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0,
      .logicalShift .W64 .ORR .x0 .xzr .x0 .LSL 0,
      .addSubImm .W64 .ADD .x1 .sp 0 false] s = setupEvents s.pc s.sp := by
  have subtract : (Arm64.AddWithCarry64 s.sp 18446744073709551567#64 true).1 = s.sp - 48#64 :=
    addWithCarry64_sub s.sp 48#64
  simp [decodedEvents, instructionObservation, setupEvents, dataAccesses, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal,
    Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPC, Arm64.State.advancePC,
    subtract, addWithCarry64_add, BitVec.add_assoc]

private theorem entry_events {base : Word} (c : Invocation base) :
    decodedEvents beforeCall c.cpu = frameEnterEvents base c.cpu.sp 96#64 ++
      setupEvents (base + 28#64) (c.cpu.sp - 96#64) := by
  rw [beforeCall, decodedEvents_append, save_code_events _ _ c.stackAligned c.saved_aligned c.frame_writable,
    enter_code _ _ c.stackAligned c.saved_aligned c.frame_writable, setup_events]
  have pc : (enteredState c.cpu 96#64).pc = base + 28#64 := congrArg (· + 28#64) c.pc
  rw [pc, c.pc]
  rfl

private theorem branch_site {base : Word} (c : Invocation base) : (entered c.cpu).pc = base + 44#64 :=
  (entry_facts c.cpu).pc.trans (congrArg (· + 44#64) c.pc)

private theorem child_public {base : Word} {a b : Invocation base} (same : SamePublic a b) :
    Crypto.BlsFpCanonical.ARM64.StandardCall.SamePublic a.child b.child := by
  have l := a.call_facts
  have r := b.call_facts
  have stack : locals a.cpu = locals b.cpu := congrArg (· - 144#64) same.1
  exact ⟨l.stack.trans (stack.trans r.stack.symm), l.input.trans (same.2.1.trans r.input.symm),
    l.destination.trans (stack.trans r.destination.symm), l.link.trans r.link.symm⟩

private theorem restore_trace {base : Word} {c : Invocation base} {w : Words} {pc sp link : Word}
    (r : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c))
    (m : (childFinish c).mem = nestedMemory c w) (enc : EncodingFacts (childFinish c))
    (returned : ReturnFacts c) (site : (encoded (childFinish c)).pc = pc)
    (stack : (encoded (childFinish c)).sp = sp) (target : c.cpu.readReg64 .lr = link) :
    decodedEvents restore (encoded (childFinish c)) =
      [⟨pc, pc + 4#64, sp, sp + 48#64, []⟩] ++
        Crypto.HMACSHA256.ARM64.frameReturnEvents (pc + 4#64) (sp + 48#64) 96#64 link := by
  let leave := released (encoded (childFinish c))
  have grant := c.restore_grants r m enc
  have exit : finished c = restoreState leave 96#64 := c.restores r m enc
  have atReturn : leave.mem.read64 (leave.sp + 8#64) = link :=
    (congrArg State.pc exit).symm.trans (returned.pc.trans target)
  have same : restore = Crypto.BlsFpCanonical.ARM64.StandardCall.afterCall := rfl
  rw [same]
  exact Crypto.BlsFpCanonical.ARM64.StandardCall.suffix_at _ site stack grant.2.1 grant.2.2 atReturn

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem public_trace {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {x₀ x₁ x₂ x₃ x₄ x₅ y₀ y₁ y₂ y₃ y₄ y₅ : List InstructionObservation} {w v : Words}
    (left : Path a x₀ x₁ x₂ x₃ x₄ x₅) (right : Path b y₀ y₁ y₂ y₃ y₄ y₅)
    (rA : Crypto.BlsFpCanonical.ARM64.StandardCall.Result a.child (childFinish a))
    (rB : Crypto.BlsFpCanonical.ARM64.StandardCall.Result b.child (childFinish b))
    (mA : (childFinish a).mem = nestedMemory a w) (mB : (childFinish b).mem = nestedMemory b v)
    (encodeA : EncodingFacts (childFinish a)) (encodeB : EncodingFacts (childFinish b))
    (retA : ReturnFacts a) (retB : ReturnFacts b) :
    (x₀ ++ [instructionObservation call (entered a.cpu)] ++
      (x₁ ++ [instructionObservation Crypto.BlsFpCanonical.ARM64.StandardCall.call (Crypto.BlsFpCanonical.ARM64.StandardCall.entered a.child.cpu)] ++
        x₂ ++ x₃) ++ x₄ ++ x₅) =
    (y₀ ++ [instructionObservation call (entered b.cpu)] ++
      (y₁ ++ [instructionObservation Crypto.BlsFpCanonical.ARM64.StandardCall.call (Crypto.BlsFpCanonical.ARM64.StandardCall.entered b.child.cpu)] ++
        y₂ ++ y₃) ++ y₄ ++ y₅) := by
  have sameLocals : locals a.cpu = locals b.cpu := congrArg (· - 144#64) same.1
  have prefixEqual : x₀ = y₀ := by
    rw [Crypto.BlsFpCanonical.ARM64.StandardCall.replay_observes left.entryProof, Crypto.BlsFpCanonical.ARM64.StandardCall.replay_observes right.entryProof,
      entry_events, entry_events, same.1]
  have callEqual : instructionObservation call (entered a.cpu) = instructionObservation call (entered b.cpu) :=
    call_observation_public _ ((branch_site a).trans (branch_site b).symm)
      ((entry_facts a.cpu).stack.trans (sameLocals.trans (entry_facts b.cpu).stack.symm))
  have midEqual := Crypto.BlsFpCanonical.ARM64.StandardCall.public_trace (child_public same) left.child right.child
  have afterA := a.child_return rA
  have afterB := b.child_return rB
  have encodeEqual : x₄ = y₄ := by
    rw [Crypto.BlsFpCanonical.ARM64.StandardCall.replay_observes left.encoding, Crypto.BlsFpCanonical.ARM64.StandardCall.replay_observes right.encoding,
      encodeA.trace, encodeB.trace, afterA.1, afterB.1, afterA.2.1, afterB.2.1, afterA.2.2.2, afterB.2.2.2,
      sameLocals, same.2.2.1]
  have pcA : (encoded (childFinish a)).pc = base + 96#64 := by rw [encodeA.pc, afterA.1, BitVec.add_assoc]; rfl
  have pcB : (encoded (childFinish b)).pc = base + 96#64 := by rw [encodeB.pc, afterB.1, BitVec.add_assoc]; rfl
  have tailEqual : x₅ = y₅ := by
    rw [Crypto.BlsFpCanonical.ARM64.StandardCall.replay_observes left.tail, Crypto.BlsFpCanonical.ARM64.StandardCall.replay_observes right.tail,
      restore_trace rA mA encodeA retA pcA (encodeA.stack.trans afterA.2.1) rfl,
      restore_trace rB mB encodeB retB pcB (encodeB.stack.trans (afterB.2.1.trans sameLocals.symm)) same.2.2.2.symm]
  rw [prefixEqual, callEqual, midEqual, encodeEqual, tailEqual]

end Crypto.BlsFpToBytes.ARM64.StandardCall
