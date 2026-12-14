import Proofs.BlsFp12Frobenius.ARMRefinement
import Proofs.BlsFp2Mul.ARMTraceExact
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure SamePublic (s t : Arm64.State) : Prop where
  sp : s.sp = t.sp
  input : ARM64.input s = ARM64.input t
  output : ARM64.output s = ARM64.output t
  link : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.scratch {s t : Arm64.State} (same : SamePublic s t) : scratch s = scratch t := by
  unfold ARM64.scratch
  rw [same.sp]

def quiet (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

private theorem data_control {base : Word} {initial s : Arm64.State} (i : Fin 6)
    (pointers : Pointers base initial s i.val) (pc : s.pc = base + 128#64) :
    decodedEvents count s =
      [quiet (base+128#64) (scratch initial), quiet (base+132#64) (scratch initial),
       ⟨base+136#64, (if i.val = 5 then base+140#64 else base+48#64),
        scratch initial, scratch initial, []⟩] := by
  have counter := pointers.counter
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at counter
  fin_cases i <;>
    simp (config := {decide := true}) [count, Crypto.Poly1305.ARM64.addImm, quiet, decodedEvents,
      instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.ConditionHolds, Arm64.State.setPState, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add,
      pc, counter, pointers.stack, BitVec.add_assoc]

theorem count_public {base : Word} {initialS initialT s t : Arm64.State} (i : Fin 6)
    (same : SamePublic initialS initialT)
    (one : Pointers base initialS s i.val) (two : Pointers base initialT t i.val)
    (pcS : s.pc = base + 128#64) (pcT : t.pc = base + 128#64) :
    decodedEvents count s = decodedEvents count t := by
  rw [data_control i one pcS, data_control i two pcT, same.scratch]

theorem neg_child_public {base : Word} {s t outS outT : Arm64.State} {one two}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (dest : s.readReg64 .x0 = t.readReg64 .x0) (src : s.readReg64 .x1 = t.readReg64 .x1)
    (lr : s.readReg64 .lr = t.readReg64 .lr)
    (a : Crypto.Poly1305.ARM64.Replay (BlsFpNeg.ARM64.Standard.Actual.image base) s BlsFpNeg.ARM64.Standard.Actual.fullCode one outS)
    (b : Crypto.Poly1305.ARM64.Replay (BlsFpNeg.ARM64.Standard.Actual.image base) t BlsFpNeg.ARM64.Standard.Actual.fullCode two outT) :
    one = two := by
  apply BlsFpNeg.ARM64.Standard.Actual.public_trace a b
  refine ⟨pc, stack, ?_⟩
  intro r hit
  change r ∈ ([0, 1, 30] : List (BitVec 5)) at hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact dest
  · exact src
  · exact lr

theorem mul_child_public {base : Word} {s t outS outT : Arm64.State} {one two}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (dest : s.readReg64 .x0 = t.readReg64 .x0) (src : s.readReg64 .x1 = t.readReg64 .x1)
    (factor : s.readReg64 .x2 = t.readReg64 .x2) (lr : s.readReg64 .lr = t.readReg64 .lr)
    (a : Crypto.Poly1305.ARM64.Replay (BlsFp2MulStandard.ARM64.image base) s BlsFp2MulStandard.ARM64.code one outS)
    (b : Crypto.Poly1305.ARM64.Replay (BlsFp2MulStandard.ARM64.image base) t BlsFp2MulStandard.ARM64.code two outT) :
    one = two := by
  apply BlsFp2MulStandard.ARM64.public_trace a b
  refine ⟨pc, stack, ?_⟩
  intro r hit
  change r ∈ ([0, 1, 2, 30] : List (BitVec 5)) at hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact dest
  · exact src
  · exact factor
  · exact lr

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem prepare_multiply_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents readyMultiply s = decodedEvents readyMultiply t := by
  simp (config := {decide := true}) [readyMultiply, Crypto.Poly1305.ARM64.addImm, decodedEvents,
    instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, pc, sp, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem prepare_negate_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents readyNegate s = decodedEvents readyNegate t := by
  simp (config := {decide := true}) [readyNegate, Crypto.Poly1305.ARM64.addImm, decodedEvents,
    instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, pc, sp, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem product_public {base : Word} {initialS initialT beforeS beforeT s t outS outT : Arm64.State} {a b}
    (i : Fin 6) (same : SamePublic initialS initialT)
    (stateS : ScratchLane base initialS beforeS s i) (stateT : ScratchLane base initialT beforeT t i)
    (left : ProductTrace base initialS s outS i a) (right : ProductTrace base initialT t outT i b) :
    a = b := by
  obtain ⟨u, replayS, exactS⟩ := left.replay
  obtain ⟨v, replayT, exactT⟩ := right.replay
  have pc := stateS.pc.trans stateT.pc.symm
  have sp : s.sp = t.sp := by rw [stateS.pointers.stack, stateT.pointers.stack, same.scratch]
  have child : u = v := by
    apply mul_child_public _ _ _ _ _ _ replayS replayT
    · rw [left.operandsReady.pc, right.operandsReady.pc]
    · rw [left.operandsReady.stack, right.operandsReady.stack, same.scratch]
    · rw [left.operandsReady.src, right.operandsReady.src, same.scratch]
    · rw [left.operandsReady.factor, right.operandsReady.factor]
    · rw [left.operandsReady.dst, right.operandsReady.dst, same.output]
    · rw [left.childLink, right.childLink]
  rw [exactS, exactT, prepare_multiply_public pc sp, child]
  exact congrArg (fun call => decodedEvents readyMultiply t ++ (call :: v))
    (call_observation_public _ (left.callSite.trans right.callSite.symm)
      (by rw [left.callStack, right.callStack, same.scratch]))


end Crypto.BlsFp12Frobenius.ARM64
