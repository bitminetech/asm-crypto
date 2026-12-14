import Proofs.BlsFp2Sqrt.ARMPowerChild
import Proofs.BlsFp2Sqrt.ARMInverse
import Proofs.BlsFp2Sqrt.ARMBinaryPublic
import Proofs.BlsFp2Sqrt.Montgomery

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFp2Inverse.ARM64 (Kept inverseInvocation inverseView)
open Crypto.BlsFp12Mul.ARM64 (view_reg view_sp)
open EthLib.Cryptography.Bls (Fp)

structure StackedResult (entry out : State) (bytes : Nat) (output : Address) (value : Nat) : Prop where
  returns : out.pc = entry.readReg64 .lr
  stack : out.sp = entry.sp
  live : out.status = .Running
  argInput : out.readReg64 .x20 = entry.readReg64 .x20
  argOutput : out.readReg64 .x19 = entry.readReg64 .x19
  kept : Kept entry out
  valueStored : fieldValue out.mem output = value
  outside : ∀ p, ¬(nestedFrame entry bytes).Contains p → ¬(Crypto.BlsFp2Mul.fieldRegion output).Contains p →
    out.mem.cells p = entry.mem.cells p

private theorem flag_preserved {base : Address} {s : State} {site : CallSite}
    (member : site ∈ callSites) (pc : s.pc = base + BitVec.ofNat 64 site.start)
    (aligned : s.spAligned = true) :
    (called site s).readReg64 .x21 = s.readReg64 .x21 ∧
    (called site s).readReg64 .x22 = s.readReg64 .x22 := by
  have prepared := prepare_effect base site s member pc aligned
  unfold called CallSite.call
  rw [Crypto.Poly1305.ARM64.call_state]
  exact ⟨prepared.norm, prepared.delta⟩

private theorem complete_child {base : Address} (c : Invocation base) {s t : State} {site : CallSite}
    (before : Cursor base c.cpu s site.start) (member : site ∈ callSites)
    {front inner : List InstructionObservation}
    (entry : Dispatch base c.cpu s site front)
    (body : LinkedExecution (imageAt base) (called site s) inner t)
    (target : Fin 4) {size value : Nat} (fits : size ≤ 1040)
    (result : StackedResult (called site s) t size (slot c.cpu target).base value) :
    LinkedExecution (imageAt base) s (front ++ inner) t ∧ Updated base c.cpu s t site.offset target value := by
  have unchanged (p : Address) (child : ¬(childArea c.cpu).Contains p) (slot : ¬(slot c.cpu target).Contains p) :
      t.mem.cells p = s.mem.cells p :=
    (result.outside p (fun hit => child (nested_frame_inside c entry.entry.pointers size fits p hit)) slot).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) entry.memory)
  have path := entry.path.append body
  have childInside (p : Address) (hit : (childArea c.cpu).Contains p) : (frame c.cpu).Contains p :=
    Crypto.HMACSHA256.regionSlice_inside _ _ _ (frame_valid c)
      (by change 0 + 1040 ≤ 1328; decide) p hit
  have ctx := before.context.advance path
    (fun p constants => unchanged p (fun hit => c.constantsDisjoint p (.inr (childInside p hit)) constants)
      (fun hit => c.constantsDisjoint p (.inr (slot_inside c target p hit)) constants))
    (fun p input => unchanged p (fun hit => c.stackInput p ⟨childInside p hit, input⟩)
      (fun hit => c.stackInput p ⟨slot_inside c target p hit, input⟩))
    (fun p saved => unchanged p (fun hit => child_saved_disjoint c p ⟨hit, saved⟩)
      (fun hit => slot_saved_disjoint c target p ⟨hit, saved⟩))
    (fun p outside => unchanged p (fun hit => outside (childInside p hit))
      (fun hit => outside (slot_inside c target p hit)))
  have flags := flag_preserved member before.pc (work_aligned c before.pointers)
  have held : Pointers base c.cpu t :=
    ⟨result.argInput.trans entry.entry.pointers.input, result.argOutput.trans entry.entry.pointers.output,
      (result.kept.regs 23#5 (by decide)).trans entry.entry.pointers.exponent,
      result.stack.trans entry.entry.pointers.work⟩
  exact ⟨path, ⟨⟨held, ctx, result.returns.trans entry.entry.link, result.live⟩, result.valueStored,
    unchanged, (result.kept.regs 21#5 (by decide)).trans flags.1,
    (result.kept.regs 22#5 (by decide)).trans flags.2⟩⟩

def powerInput (base : Address) (origin s : State) (site : CallSite) : Nat :=
  fieldValue s.mem (site.firstArg.address base origin)

theorem power_exponent_value {base : Address} {s : State} (c : Invocation base)
    (ctx : Context base c.cpu s) (log : s.readReg64 .x1 = (exponentArea base).base)
    (child : BlsFpPow.ARM64.Standard.Invocation (powerAt base)) (cpu : child.cpu = powerView base s) :
    child.exponentWords.value = BlsFpSqrt.exponent := by
  change (readWords child.cpu.mem (BlsFpPow.ARM64.Standard.exponentArea child.cpu).base).value = _
  rw [cpu, power_exponent, power_read_words]
  change (readWords s.mem (s.readReg64 .x1)).value = _
  rw [log, ← c.exponentValue]
  congr 1
  apply read_field_agree _ c.constantsValid.1
  exact fun p hit => ctx.constants p (.inl hit)

private theorem power_complete {base : Address} (c : Invocation base) {s t : State} {site : CallSite}
    (member : site ∈ callSites) (before : Cursor base c.cpu s site.start)
    (target : Fin 4) (writes : site.thirdArg = some (.work target))
    {front inner : List InstructionObservation}
    (entry : Dispatch base c.cpu s site front)
    (body : LinkedExecution (imageAt base) (called site s) inner t)
    (result : PowerResult (called site s) t BlsFpSqrt.exponent) :
    LinkedExecution (imageAt base) s (front ++ inner) t ∧
      Updated base c.cpu s t site.offset target (fromFp (power (toFp (powerInput base c.cpu s site)))) := by
  have outArg := entry.entry.arg2 (.work target) writes
  have exactValue := result.value
  rw [outArg, entry.entry.arg0, entry.memory] at exactValue
  have whole : StackedResult (called site s) t 944 (slot c.cpu target).base
      (fromFp (power (toFp (powerInput base c.cpu s site)))) := by
    refine ⟨result.returns, result.stack, result.live, result.input, result.output, result.kept,
      exactValue, ?_⟩
    intro p stack output
    exact result.frame p stack (fun hit => output (by simpa only [BlsFpPow.ARM64.Standard.outputArea, outArg] using hit))
  exact complete_child c before member entry body target (by decide) whole

theorem power_stage_pair {base : Address} (c d : Invocation base) {s t : State} (site : CallSite)
    (member : site ∈ callSites) (routine : site.routine = .power)
    (left : Cursor base c.cpu s site.start) (right : Cursor base d.cpu t site.start)
    (layout : SameLayout c.cpu d.cpu) (target source : Fin 4)
    (writes : site.thirdArg = some (.work target)) (reads : site.firstArg = .work source)
    (exponent : site.secondArg = .sqrtExponent) (apart : target ≠ source)
    (reducedS : powerInput base c.cpu s site < modulus)
    (reducedT : powerInput base d.cpu t site < modulus) :
    ∃ s' t' events, events.length ≤ 230032 ∧ LinkedExecution (imageAt base) s events s' ∧ LinkedExecution (imageAt base) t events t' ∧
      Updated base c.cpu s s' site.offset target (fromFp (power (toFp (powerInput base c.cpu s site)))) ∧
      Updated base d.cpu t t' site.offset target (fromFp (power (toFp (powerInput base d.cpu t site)))) := by
  have aS := work_aligned c left.pointers
  have aT := work_aligned d right.pointers
  obtain ⟨frontS, callS⟩ := dispatch left.pointers left.pc left.live aS c.alignedPC left.context member
  obtain ⟨frontT, callT⟩ := dispatch right.pointers right.pc right.live aT d.alignedPC right.context member
  let es := called site s
  let et := called site t
  have ctxS := call_context c left.context callS
  have ctxT := call_context d right.context callT
  have preS : fieldValue es.mem (es.readReg64 .x0) < modulus := by
    rw [callS.entry.arg0, callS.memory]
    exact reducedS
  have preT : fieldValue et.mem (et.readReg64 .x0) < modulus := by
    rw [callT.entry.arg0, callT.memory]
    exact reducedT
  let cs := power_invocation c site callS.entry ctxS routine (power_normal member routine) source target reads writes exponent apart preS
  let ct := power_invocation d site callT.entry ctxT routine (power_normal member routine) source target reads writes exponent apart preT
  have viewS : cs.cpu = powerView base es := rfl
  have viewT : ct.cpu = powerView base et := rfl
  have exS := power_exponent_value c ctxS ((callS.entry.arg1 (power_normal member routine)).trans (by rw [exponent]; rfl)) cs viewS
  have exT := power_exponent_value d ctxT ((callT.entry.arg1 (power_normal member routine)).trans (by rw [exponent]; rfl)) ct viewT
  have regs := trace_call_public layout callS.entry callT.entry (by rw [writes]; rfl)
  have shared : BlsFpPow.ARM64.Standard.SamePublic cs ct := by
    refine ⟨?_, ?_, ?_, exS.trans exT.symm, ?_, ?_⟩
    · rw [viewS, viewT]
      exact regs.stack
    · rw [viewS, viewT, power_input, power_input]
      exact regs.values 0#5 (by decide)
    · rw [viewS, viewT, power_exponent, power_exponent]
      exact regs.values 1#5 (by decide)
    · rw [viewS, viewT, power_output, power_output]
      exact regs.values 2#5 (by decide)
    · rw [viewS, viewT]
      exact regs.values 30#5 (by decide)
  obtain ⟨s', t', trace, count, childS, childT, resultS, resultT⟩ := power_pair viewS viewT shared
  rw [exS] at resultS
  rw [exT] at resultT
  obtain ⟨pathS, updatedS⟩ := power_complete c member left target writes callS childS resultS
  obtain ⟨pathT, updatedT⟩ := power_complete d member right target writes callT childT resultT
  have sameFront : frontS = frontT := callS.observations.trans
    ((trace_prefix_public member layout left.pointers right.pointers (left.pc.trans right.pc.symm) aS aT).trans
      callT.observations.symm)
  have first : frontS.length ≤ 4 := by
    rw [callS.observations, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length, List.length_singleton]
    simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h|h|h <;> subst site <;> decide +kernel
  have header : (frontS ++ trace).length ≤ 230032 := by
    change trace.length ≤ 230000 at count
    rw [List.length_append]
    omega
  exact ⟨s', t', _, header, pathS, sameFront.symm ▸ pathT, updatedS, updatedT⟩

private theorem inverse_complete {base : Address} (c : Invocation base) {s t : State}
    (before : Cursor base c.cpu s inverted.start)
    {front inner : List InstructionObservation} (entry : Dispatch base c.cpu s inverted front)
    (body : LinkedExecution (imageAt base) (called inverted s) inner t)
    (result : BlsFp2Inverse.ARM64.InverseResult (called inverted s) t) :
    LinkedExecution (imageAt base) s (front ++ inner) t ∧
      Updated base c.cpu s t inverted.offset 0
        (fromFp (toFp (fieldValue s.mem (slot c.cpu 1).base)).inverse) := by
  have input : (called inverted s).readReg64 .x0 = (slot c.cpu 1).base := entry.entry.arg0
  have output : (called inverted s).readReg64 .x1 = (slot c.cpu 0).base := entry.entry.arg1 rfl
  have stored := result.value
  change fieldValue t.mem ((called inverted s).readReg64 .x1) =
    fromFp (toFp (fieldValue (called inverted s).mem ((called inverted s).readReg64 .x0))).inverse at stored
  rw [input, output, entry.memory] at stored
  have inner : StackedResult (called inverted s) t 1040 (slot c.cpu 0).base
      (fromFp (toFp (fieldValue s.mem (slot c.cpu 1).base)).inverse) := by
    refine ⟨result.returns, result.stack, result.live, result.input, result.output, result.kept,
      stored, ?_⟩
    intro p stack unchanged
    apply result.frame p stack
    simpa only [BlsFpInverse.ARM64.Standard.outputArea, output] using unchanged
  exact complete_child c before (by decide +kernel) entry body 0 (by decide) inner

theorem inverse_stage_pair {base : Address} (c d : Invocation base) {s t : State}
    (left : Cursor base c.cpu s inverted.start) (right : Cursor base d.cpu t inverted.start)
    (layout : SameLayout c.cpu d.cpu)
    (reducedS : fieldValue s.mem (slot c.cpu 1).base < modulus)
    (reducedT : fieldValue t.mem (slot d.cpu 1).base < modulus) :
    ∃ s' t' events, events.length ≤ 230032 ∧ LinkedExecution (imageAt base) s events s' ∧ LinkedExecution (imageAt base) t events t' ∧
      Updated base c.cpu s s' inverted.offset 0 (fromFp (toFp (fieldValue s.mem (slot c.cpu 1).base)).inverse) ∧
      Updated base d.cpu t t' inverted.offset 0 (fromFp (toFp (fieldValue t.mem (slot d.cpu 1).base)).inverse) := by
  have member : inverted ∈ callSites := by decide +kernel
  have aS := work_aligned c left.pointers
  have aT := work_aligned d right.pointers
  obtain ⟨frontS, callS⟩ := dispatch left.pointers left.pc left.live aS c.alignedPC left.context member
  obtain ⟨frontT, callT⟩ := dispatch right.pointers right.pc right.live aT d.alignedPC right.context member
  let es := called inverted s
  let et := called inverted t
  have ctxS := call_context c left.context callS
  have ctxT := call_context d right.context callT
  have inputS : es.readReg64 .x0 = (slot c.cpu 1).base := callS.entry.arg0
  have inputT : et.readReg64 .x0 = (slot d.cpu 1).base := callT.entry.arg0
  have outputS : es.readReg64 .x1 = (slot c.cpu 0).base := callS.entry.arg1 rfl
  have outputT : et.readReg64 .x1 = (slot d.cpu 0).base := callT.entry.arg1 rfl
  have validS : BlsFpInverse.ARM64.Standard.inputValue es < modulus := by
    change fieldValue es.mem (es.readReg64 .x0) < modulus
    rw [inputS, callS.memory]
    exact reducedS
  have validT : BlsFpInverse.ARM64.Standard.inputValue et < modulus := by
    change fieldValue et.mem (et.readReg64 .x0) < modulus
    rw [inputT, callT.memory]
    exact reducedT
  let readyS := inverse_ready c callS.entry ctxS validS
  let readyT := inverse_ready d callT.entry ctxT validT
  have shared : BlsFpInverse.ARM64.Standard.SamePublic (inverseInvocation readyS) (inverseInvocation readyT) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change es.sp = et.sp
      rw [callS.entry.pointers.work, callT.entry.pointers.work, work_base, work_base, layout.stack]
    · change es.readReg64 .x0 = et.readReg64 .x0
      rw [inputS, inputT]
      exact same_arg layout base (.work 1)
    · change es.readReg64 .x1 = et.readReg64 .x1
      rw [outputS, outputT]
      exact same_arg layout base (.work 0)
    · change es.readReg64 .lr = et.readReg64 .lr
      exact callS.entry.link.trans callT.entry.link.symm
  obtain ⟨s', t', events, count, pathS, pathT, resultS, resultT⟩ := inverse_pair readyS readyT shared
  obtain ⟨walkS, updateS⟩ := inverse_complete c left callS pathS resultS
  obtain ⟨walkT, updateT⟩ := inverse_complete d right callT pathT resultT
  have eq : frontS = frontT := callS.observations.trans
    ((trace_prefix_public member layout left.pointers right.pointers (left.pc.trans right.pc.symm) aS aT).trans
      callT.observations.symm)
  have first : frontS.length = 3 := by
    rw [callS.observations, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length, List.length_singleton]
    rfl
  have total : (frontS ++ events).length ≤ 230032 := by
    change events.length ≤ 230020 at count
    rw [List.length_append, first]
    omega
  exact ⟨s', t', _, total, walkS, eq.symm ▸ walkT, updateS, updateT⟩

end Crypto.BlsFp2Sqrt.ARM64
