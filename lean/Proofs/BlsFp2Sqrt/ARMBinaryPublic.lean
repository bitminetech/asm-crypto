import Proofs.BlsFp2Sqrt.ARMBinary
import Proofs.BlsFpMul.ARMReplay
import Proofs.BlsFpAdd.ARMTrace

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.BlsFp12Conjugate.ARM64 (move)

structure SameLayout (s t : State) : Prop where
  stack : s.sp = t.sp
  input : (inputArea s).base = (inputArea t).base
  output : (outputArea s).base = (outputArea t).base

theorem same_arg {s t : State} (same : SameLayout s t) (base : Address) (operand : Pointer) :
    operand.address base s = operand.address base t := by
  cases operand with
  | input i => simp only [Pointer.address, same.input]
  | work i => simp only [Pointer.address, slot, frame, same.stack]
  | sqrtExponent => rfl

theorem trace_prefix_public {base : Address} {site : CallSite} {originS originT s t : State}
    (member : site ∈ callSites) (same : SameLayout originS originT)
    (ps : Pointers base originS s) (pt : Pointers base originT t)
    (pc : s.pc = t.pc) (alignS : s.spAligned = true) (alignT : t.spAligned = true) :
    decodedEvents site.prepare s ++ [instructionObservation site.call (runDecoded site.prepare s)] =
      decodedEvents site.prepare t ++ [instructionObservation site.call (runDecoded site.prepare t)] := by
  have stack : s.sp = t.sp := by rw [ps.work, pt.work, work_base, work_base, same.stack]
  simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h <;> subst site
  all_goals simp (config := {decide := true}) [CallSite.prepare, Pointer.arg, CallSite.call,
    decodedEvents, instructionObservation, dataAccesses, runDecoded, addImm, move,
    execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_add, execLogicalShift, evalLogical,
    shiftVal, shift64, checkRegSPAligned, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    alignS, alignT, pc, stack, BitVec.add_assoc]

theorem trace_call_public {base : Address} {site : CallSite} {left right s t : State}
    (same : SameLayout left right) (es : Entered base left s site) (et : Entered base right t site)
    (third : site.half = true ∨ site.thirdArg.isSome = true) :
    PublicRegisters ([0, 1, 2, 30] : List (BitVec 5)) s t := by
  refine ⟨es.pc.trans et.pc.symm, ?_, ?_⟩
  · rw [es.pointers.work, et.pointers.work, work_base, work_base, same.stack]
  · intro i allowed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
    rcases allowed with rfl | rfl | rfl | rfl
    · exact es.arg0.trans ((same_arg same base _).trans et.arg0.symm)
    · exact es.arg1.trans ((same_arg same base _).trans et.arg1.symm)
    · rcases third with half | present
      · exact (es.half half).trans (et.half half).symm
      · cases h : site.thirdArg with
        | none => simp [h] at present
        | some ptr => exact (es.arg2 ptr h).trans ((same_arg same base _).trans (et.arg2 ptr h).symm)
    · exact es.link.trans et.link.symm

theorem product_observations {base : Address} {site : CallSite} {originS originT s t u v : State}
    (member : site ∈ callSites) (third : site.half = true ∨ site.thirdArg.isSome = true)
    (same : SameLayout originS originT) (left : Cursor base originS s site.start)
    (right : Cursor base originT t site.start)
    (alignS : s.spAligned = true) (alignT : t.spAligned = true)
    {ds dt bs bt : List InstructionObservation}
    (callS : Dispatch base originS s site ds) (callT : Dispatch base originT t site dt)
    (runS : Replay (imageAt base .multiply) (called site s) BlsFpMul.ARM64.code bs u)
    (runT : Replay (imageAt base .multiply) (called site t) BlsFpMul.ARM64.code bt v) :
    ds ++ bs = dt ++ bt := by
  rw [callS.observations, callT.observations,
    trace_prefix_public member same left.pointers right.pointers (left.pc.trans right.pc.symm) alignS alignT,
    BlsFpMul.ARM64.public_trace runS runT (trace_call_public same callS.entry callT.entry third)]

theorem addition_observations {base : Address} {site : CallSite} {originS originT s t u v : State}
    (member : site ∈ callSites) (third : site.half = true ∨ site.thirdArg.isSome = true)
    (same : SameLayout originS originT) (left : Cursor base originS s site.start)
    (right : Cursor base originT t site.start)
    (alignS : s.spAligned = true) (alignT : t.spAligned = true)
    {ds dt bs bt : List InstructionObservation}
    (callS : Dispatch base originS s site ds) (callT : Dispatch base originT t site dt)
    (runS : Replay (imageAt base .addition) (called site s) BlsFpAdd.ARM64.code bs u)
    (runT : Replay (imageAt base .addition) (called site t) BlsFpAdd.ARM64.code bt v) :
    ds ++ bs = dt ++ bt := by
  rw [callS.observations, callT.observations,
    trace_prefix_public member same left.pointers right.pointers (left.pc.trans right.pc.symm) alignS alignT,
    BlsFpAdd.ARM64.public_trace runS runT (trace_call_public same callS.entry callT.entry third)]

theorem product_stage_pair {base : Address} (c d : Invocation base) (site : CallSite) {s t : State}
    (member : site ∈ callSites) (operation : site.routine = .multiply) (target : Fin 4)
    (writes : site.firstArg = .work target) (third : site.half = true ∨ site.thirdArg.isSome = true)
    (left : Cursor base c.cpu s site.start) (right : Cursor base d.cpu t site.start)
    (shared : SameLayout c.cpu d.cpu)
    (canonicalS : rightValue base c.cpu s site < BlsFpNeg.modulus)
    (canonicalT : rightValue base d.cpu t site < BlsFpNeg.modulus) :
    ∃ s' t' events, events.length ≤ 512 ∧ Crypto.ARM64.Linked.LinkedExecution (imageAt base) s events s' ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) t events t' ∧
      Updated base c.cpu s s' site.offset target
        (BlsFpMul.referenceValue (leftValue base c.cpu s site) (rightValue base c.cpu s site)) ∧
      Updated base d.cpu t t' site.offset target
        (BlsFpMul.referenceValue (leftValue base d.cpu t site) (rightValue base d.cpu t site)) := by
  obtain ⟨s', ds, es, pathS, callS, runS, resultsS⟩ :=
    product_stage c site member operation left target writes third canonicalS
  obtain ⟨t', dt, et, pathT, callT, runT, resultsT⟩ :=
    product_stage d site member operation right target writes third canonicalT
  have agrees := product_observations member third shared left right (work_aligned c left.pointers)
    (work_aligned d right.pointers) callS callT runS runT
  have bound : (ds ++ es).length ≤ 512 := by
    rw [List.length_append, runS.event_count, callS.observations, List.length_append,
      Crypto.HMACSHA256.ARM64.decodedEvents_length, List.length_singleton]
    simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h|h|h <;> subst site <;> decide +kernel
  exact ⟨s', t', _, bound, pathS, agrees.symm ▸ pathT, resultsS, resultsT⟩

theorem addition_stage_pair {base : Address} (c d : Invocation base) (site : CallSite) {s t : State}
    (member : site ∈ callSites) (operation : site.routine = .addition) (target : Fin 4)
    (writes : site.firstArg = .work target) (third : site.half = true ∨ site.thirdArg.isSome = true)
    (left : Cursor base c.cpu s site.start) (right : Cursor base d.cpu t site.start)
    (shared : SameLayout c.cpu d.cpu)
    (leftS : leftValue base c.cpu s site < BlsFpNeg.modulus)
    (rightS : rightValue base c.cpu s site < BlsFpNeg.modulus)
    (leftT : leftValue base d.cpu t site < BlsFpNeg.modulus)
    (rightT : rightValue base d.cpu t site < BlsFpNeg.modulus) :
    ∃ s' t' events, events.length ≤ 512 ∧ Crypto.ARM64.Linked.LinkedExecution (imageAt base) s events s' ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) t events t' ∧
      Updated base c.cpu s s' site.offset target
        ((leftValue base c.cpu s site + rightValue base c.cpu s site) % BlsFpNeg.modulus) ∧
      Updated base d.cpu t t' site.offset target
        ((leftValue base d.cpu t site + rightValue base d.cpu t site) % BlsFpNeg.modulus) := by
  obtain ⟨s', ds, es, pathS, callS, runS, resultsS⟩ :=
    addition_stage c site member operation left target writes third leftS rightS
  obtain ⟨t', dt, et, pathT, callT, runT, resultsT⟩ :=
    addition_stage d site member operation right target writes third leftT rightT
  have agrees := addition_observations member third shared left right (work_aligned c left.pointers)
    (work_aligned d right.pointers) callS callT runS runT
  have bound : (ds ++ es).length ≤ 512 := by
    rw [List.length_append, runS.event_count, callS.observations, List.length_append,
      Crypto.HMACSHA256.ARM64.decodedEvents_length, List.length_singleton]
    simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h|h|h <;> subst site <;> decide +kernel
  exact ⟨s', t', _, bound, pathS, agrees.symm ▸ pathT, resultsS, resultsT⟩

end Crypto.BlsFp2Sqrt.ARM64
