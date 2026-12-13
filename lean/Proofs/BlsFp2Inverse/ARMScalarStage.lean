import Proofs.BlsFp2Inverse.ARMScalarOperands

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (modulus)

theorem destination_owned {base : Address} (c : Invocation base) (site : Site) (p : Address)
    (hit : (site.destination.area (layout c.cpu)).Contains p) : (scope base c.cpu).exclusive p := by
  have contained := slot_inside (valid_layout c) _ (tracked_destination site) p hit
  cases site
  · exact .inr (temporary_inside c p contained)
  · exact .inr (temporary_inside c p contained)
  · exact .inl contained
  · exact .inr (temporary_inside c p contained)
  · exact .inl contained
  · exact .inr (temporary_inside c p contained)
  · exact .inl contained

def scalarCode : Operation → List Instr
  | .multiply => Crypto.BlsFpMul.ARM64.stagedCode
  | .add => Crypto.BlsFpAdd.ARM64.Standard.fullCode
  | .negate => Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode
  | .inverse => []

def scalarImage : Operation → Image
  | .multiply => .multiply
  | .add => .add
  | .negate => .negate
  | .inverse => .inverse

structure ScalarTrace (base : Address) (site : Site) (before after : State)
    (events : List InstructionObservation) : Prop where
  exactTrace : ∃ inner, Crypto.Poly1305.ARM64.Replay (imageAt base (scalarImage site.operation))
    (entered site before) (scalarCode site.operation) inner after ∧
    events = prefixTrace site before ++ inner

private theorem complete_scalar {base : Address} (c : Invocation base) {current out : State}
    (site : Site) (held : Pointers c.cpu current) (ctx : CallContext c current)
    (pc : current.pc = base + BitVec.ofNat 64 (setupOffset site)) (live : current.status = .Running)
    {events : List InstructionObservation}
    (work : LinkedExecution (imageAt base) (entered site current) events out)
    {backing : Arm64.Memory} {destination : Address} {number : Nat}
    (result : ScalarResult (entered site current) out backing destination number)
    (target : destination = (site.destination.area (layout c.cpu)).base)
    (numeric : number = site.value (valueAt (layout c.cpu) current.mem))
    (backingFrame : ∀ p, ¬(nestedFrame c.cpu).Contains p →
      backing.cells p = (entered site current).mem.cells p) :
    LinkedExecution (imageAt base) current (prefixTrace site current ++ events) out ∧
      Stage c site current out := by
  have enteredFacts := arguments_effect site current
  have ptr := entered_pointers held site
  have assigned := result.realized_value
  rw [target] at assigned
  have changed : MemoryStep (layout c.cpu) (nestedFrame c.cpu) site current.mem out.mem := by
    refine ⟨assigned.trans numeric, ?_⟩
    intro p outside spill
    have same := result.stored.outside p
    rw [target] at same
    have shape : site.destination.area (layout c.cpu) =
        Crypto.BlsFp2Mul.fieldRegion (site.destination.area (layout c.cpu)).base := by
      cases site <;> rfl
    have still := same (fun h => outside (shape.symm ▸ h))
    exact still.trans ((backingFrame p spill).trans (congrArg (fun m : Arm64.Memory => m.cells p) enteredFacts.memory))
  have entry := prefix_trace_run site pc (ctx.loaded .wrapper) live
  have run := entry.append work
  have retains := context_after ctx run (fun p constants => changed.frame p
    (fun hit => c.noConstantWrite p (destination_owned c site p hit) constants)
    (fun hit => c.noConstantWrite p (.inr (nested_inside c p hit)) constants))
  exact ⟨run, ⟨⟨result.input.trans ptr.input, result.output.trans ptr.output, result.sp.trans ptr.stack⟩,
    retains, result.pc.trans (callee_pc site pc).2, result.live.trans (enteredFacts.live.trans live),
    (arguments_kept site current).trans result.kept, changed⟩⟩

theorem add_stage {base : Address} (c : Invocation base) {s : State}
    (held : Pointers c.cpu s) (ctx : CallContext c s)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset .norm)) (live : s.status = .Running)
    (left : valueAt (layout c.cpu) s.mem (.temporary 0) < modulus)
    (right : valueAt (layout c.cpu) s.mem (.temporary 48) < modulus) :
    ∃ out trace, LinkedExecution (imageAt base) s trace out ∧ Stage c .norm s out ∧
      ScalarTrace base .norm s out trace := by
  let e := entered .norm s
  obtain ⟨dest, low, high⟩ := binary_registers held .norm (.inr rfl)
  have pc' := (callee_pc .norm pc).1
  have facts := arguments_effect .norm s
  have lowValue : fieldValue e.mem (e.readReg64 .x0) = valueAt (layout c.cpu) s.mem (.temporary 0) := by
    rw [low, facts.memory, value_at_tracked (by decide : (Slot.temporary 0).tracked)]
    rfl
  have highValue : fieldValue e.mem (e.readReg64 .x1) = valueAt (layout c.cpu) s.mem (.temporary 48) := by
    rw [high, facts.memory, value_at_tracked (by decide : (Slot.temporary 48).tracked)]
    rfl
  have atCall := enter_context ctx .norm
  have ops := add_operands atCall pc' dest low high (lowValue.symm ▸ left) (highValue.symm ▸ right)
  obtain ⟨events, replay, run, ⟨result⟩⟩ := add_run pc' (atCall.loaded .add) (facts.live.trans live) ops
    (lowValue.symm ▸ left) (highValue.symm ▸ right)
    (dest.symm ▸ slot_valid (valid_layout c) (.output 0) (by decide))
  obtain ⟨run, stage⟩ := complete_scalar c .norm held ctx pc live run result dest
    (by rw [lowValue, highValue]; rfl) (fun _ _ => rfl)
  exact ⟨_, _, run, stage, ⟨events, replay, rfl⟩⟩

theorem negate_stage {base : Address} (c : Invocation base) {s : State}
    (held : Pointers c.cpu s) (ctx : CallContext c s)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset .imag)) (live : s.status = .Running)
    (input : valueAt (layout c.cpu) s.mem (.temporary 48) < modulus) :
    ∃ out trace, LinkedExecution (imageAt base) s trace out ∧ Stage c .imag s out ∧
      ScalarTrace base .imag s out trace := by
  let e := entered .imag s
  obtain ⟨dest, arg⟩ := negate_registers held
  have pc' := (callee_pc .imag pc).1
  have facts := arguments_effect .imag s
  have value : fieldValue e.mem (e.readReg64 .x0) = valueAt (layout c.cpu) s.mem (.temporary 48) := by
    rw [arg, facts.memory, value_at_tracked (by decide : (Slot.temporary 48).tracked)]
  have atCall := enter_context ctx .imag
  have ops := negate_operands atCall pc' dest arg
  obtain ⟨events, replay, run, ⟨result⟩⟩ := neg_run pc' (atCall.loaded .negate) (facts.live.trans live) ops
    (dest.symm ▸ slot_valid (valid_layout c) (.output 48) (by decide)) (value.symm ▸ input)
  obtain ⟨run, stage⟩ := complete_scalar c .imag held ctx pc live run result dest
    (by rw [value]; rfl) (fun _ _ => rfl)
  exact ⟨_, _, run, stage, ⟨events, replay, rfl⟩⟩

private theorem multiplication_value (scalar : ScalarOperators) (site : Site)
    (op : site.operation = .multiply) (read : Slot → Nat) :
    scalar.mul (read (leafFirst site)) (read (leafSecond site)) = site.eval scalar read := by
  cases site <;> simp only [Site.operation] at op <;> first | rfl | contradiction

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem multiply_stage {base : Address} (c : Invocation base) {s : State} (site : Site)
    (op : site.operation = .multiply) (held : Pointers c.cpu s) (ctx : CallContext c s)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset site)) (live : s.status = .Running)
    (right : valueAt (layout c.cpu) s.mem (leafSecond site) < modulus) :
    ∃ out trace, LinkedExecution (imageAt base) s trace out ∧ Stage c site s out ∧
      ScalarTrace base site s out trace := by
  let e := entered site s
  obtain ⟨dest, low, high⟩ := binary_registers held site (.inl op)
  have pc' : e.pc = operationAt .multiply base := by rw [← op]; exact (callee_pc site pc).1
  have facts := arguments_effect site s
  have lowValue : fieldValue e.mem (e.readReg64 .x0) = valueAt (layout c.cpu) s.mem (leafFirst site) := by
    rw [low, facts.memory, value_at_tracked (tracked_source _ _ (leaf_input site))]
  have highValue : fieldValue e.mem (e.readReg64 .x1) = valueAt (layout c.cpu) s.mem (leafSecond site) := by
    rw [high, facts.memory, value_at_tracked (tracked_source _ _ (leaf_right site (.inl op)))]
  have atCall := enter_context ctx site
  have stack := (entered_pointers held site).stack
  have ops := multiply_operands site op atCall pc' stack dest low high (highValue.symm ▸ right)
  have valid : (Crypto.BlsFp2Mul.fieldRegion (e.readReg64 .x2)).Valid := by
    rw [dest]
    have fit := slot_valid (valid_layout c) _ (tracked_destination site)
    cases site <;> exact fit
  obtain ⟨events, replay, run, ⟨result⟩⟩ := mul_run pc' (atCall.loaded .multiply) (facts.live.trans live) ops valid
  have numeric : Crypto.BlsFpMul.referenceValue (fieldValue e.mem (e.readReg64 .x0))
        (fieldValue e.mem (e.readReg64 .x1)) = site.value (valueAt (layout c.cpu) s.mem) := by
    rw [lowValue, highValue]
    exact multiplication_value fieldOperators site op (valueAt (layout c.cpu) s.mem)
  have unchanged (p : Address) (outside : ¬(nestedFrame c.cpu).Contains p) :
      (Crypto.BlsFpMul.ARM64.frameMemory e).cells p = e.mem.cells p := by
    have away : ¬(mulSpill c.cpu).Contains p := fun h => outside (mul_spill_inside c p h)
    have safe := caller_outside_delta _ (mul_spill_valid c) p away
    rw [← mul_spill_address stack] at safe
    unfold Crypto.BlsFpMul.ARM64.frameMemory
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ safe
  obtain ⟨run, stage⟩ := complete_scalar c site held ctx pc live run result dest numeric unchanged
  refine ⟨_, _, run, stage, ⟨events, ?_, rfl⟩⟩
  rw [op]
  exact replay

end Crypto.BlsFp2Inverse.ARM64
