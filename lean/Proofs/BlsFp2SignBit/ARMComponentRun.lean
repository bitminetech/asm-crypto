import Proofs.BlsFp2SignBit.ARMComponent
import Proofs.BlsFp2SignBit.ARMPath
import Proofs.BlsFp2SignBit.ARMExterior

namespace Crypto.BlsFp2SignBit.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}

structure ComponentResult (g : ChildPoint parent upper actual) (final : State) : Prop where
  status : final.status = .Running
  returns : final.pc = actual.readReg64 .lr
  abi : ModeledCPUABI actual final
  value : final.mem.read64 (signSlot parent.cpu upper).base =
    Crypto.BlsFpSignBit.reference (readWords actual.mem (coefficient parent.cpu upper).base).bytes
  cells : ∀ p, ¬(childScope base actual).exclusive p → final.mem.cells p = actual.mem.cells p
  permissions : ∀ p, final.mem.perm p = actual.mem.perm p

theorem transport_abi {m n s t : State} (serial : ModeledCPUABI m n)
    (initial : CPUProjection m = CPUProjection s) (final : CPUProjection n = CPUProjection t) : ModeledCPUABI s t := by
  have field {A : Type} (get : State → A) (project : ∀ u, get (CPUProjection u) = get u)
      (held : get n = get m) : get t = get s := by
    have begin := congrArg get initial
    have end_ := congrArg get final
    simp only [project] at begin end_
    exact end_.symm.trans (held.trans begin)
  refine ⟨?_, field State.sp projection_sp serial.stack, field State.vregs (fun _ => rfl) serial.vectors,
    field State.fpsr (fun _ => rfl) serial.fpsr, field State.tpidrEl0 (fun _ => rfl) serial.threadPointer⟩
  funext i
  exact field (fun u => nonvolatile u i) (fun _ => projection_read64 _ _) (congrFun serial.nonvolatile i)

private theorem ChildPoint.input_protected (g : ChildPoint parent upper actual) (p : Word)
    (inside : (coefficient parent.cpu upper).Contains p) : (childScope base actual).protected p := by
  have own : (Crypto.BlsFpSignBit.ARM64.inputRegion actual).Contains p := g.input_region ▸ inside
  refine .inl (.inr (.inr (.inr (.inr ⟨own, ?_⟩))))
  intro h
  have slot := g.exclusive_inside p (.inr h)
  exact parent.separated p (.inl slot) (.inr (.inr (.inr (.inr (.inr (g.coefficient_inside p inside))))))

private theorem actual_value (g : ChildPoint parent upper actual) (finish after : State)
    (serial : Crypto.BlsFpSignBit.ARM64.Result g.invocation finish)
    (cells : SameCellsOn (childScope base actual).protected finish.mem after.mem) :
    after.mem.read64 (signSlot parent.cpu upper).base =
      Crypto.BlsFpSignBit.reference (readWords actual.mem (coefficient parent.cpu upper).base).bytes := by
  have input := g.read_words _ g.coefficient_valid g.input_protected (by cases upper <;> simp [coefficient, slice, coefficientBytes])
  have same : after.mem.read64 (signSlot parent.cpu upper).base =
      finish.mem.read64 (signSlot parent.cpu upper).base := by
    apply read64_eq_of_cells
    intro i
    symm
    apply cells _ (.inr (.inr ?_))
    rw [g.output_region]
    exact caller_region_contains_offset _ g.slot_valid _ i.isLt
  have value := serial.value
  change finish.mem.read64 (Crypto.BlsFpSignBit.ARM64.outputRegion actual).base =
    Crypto.BlsFpSignBit.reference (readWords g.view.mem (Crypto.BlsFpSignBit.ARM64.inputRegion actual).base).bytes at value
  rw [g.output_region, g.input_region, input] at value
  exact same.trans value

private theorem ChildPoint.relocate (g : ChildPoint parent upper actual) (finish : State)
    {events : List InstructionObservation}
    (path : LinkedExecution (Crypto.BlsFpSignBit.ARM64.imageAt (signBase base)) g.view events finish)
    (serial : Crypto.BlsFpSignBit.ARM64.Result g.invocation finish) :
    ∃ after, LinkedExecution (imageAt base) actual events after ∧ ComponentResult g after := by
  have entry := child_cpu (childScope base actual) actual
  obtain ⟨after, native, cpu, same⟩ := rebase path g.view_permissions entry g.borrow_agrees serial.running
  have allowed := path.borrowed_accesses g.view_permissions
  refine ⟨after, lift_sign native, ?_⟩
  refine ⟨(congrArg State.status cpu).symm.trans serial.running,
    (congrArg State.pc cpu).symm.trans serial.returns, transport_abi serial.abi entry cpu,
    actual_value g finish after serial same, ?_, native.keeps_permissions⟩
  intro p outside
  exact keeps_outside native p (fun event present writes => outside ((allowed event present).2.1 p writes))

attribute [local irreducible] Crypto.BlsFpSignBit.ARM64.finished

def componentEvents (c : Crypto.BlsFpSignBit.ARM64.Invocation (signBase base))
    (start child mul childTail select leave : List InstructionObservation) : List InstructionObservation :=
  start ++ [instructionObservation Crypto.BlsFpSignBit.ARM64.call (Crypto.BlsFpSignBit.ARM64.entered c.cpu)] ++
    (child ++ [instructionObservation Crypto.BlsFpCanonical.ARM64.call (Crypto.BlsFpCanonical.ARM64.entered c.child.cpu)] ++
      mul ++ childTail) ++ select ++ leave

def ComponentTrace (g : ChildPoint parent upper actual) (events : List InstructionObservation) : Prop :=
  let c := g.invocation
  ∃ start child mul childTail select leave w,
    events = componentEvents c start child mul childTail select leave ∧
    Crypto.BlsFpSignBit.ARM64.Path c start child mul childTail select leave ∧
    Crypto.BlsFpCanonical.ARM64.Result c.child (Crypto.BlsFpSignBit.ARM64.childFinish c) ∧
    (Crypto.BlsFpSignBit.ARM64.childFinish c).mem = Crypto.BlsFpSignBit.ARM64.nestedMemory c w ∧
    Crypto.BlsFpSignBit.ARM64.SignFacts (Crypto.BlsFpSignBit.ARM64.childFinish c) ∧
    Crypto.BlsFpSignBit.ARM64.ReturnFacts c

theorem ComponentTrace.same_public {other : Invocation base} {b : State} {x y : List InstructionObservation}
    {g : ChildPoint parent upper actual} {h : ChildPoint other upper b}
    (agree : Crypto.BlsFpSignBit.ARM64.SamePublic g.invocation h.invocation)
    (one : ComponentTrace g x) (two : ComponentTrace h y) : x = y := by
  obtain ⟨_, _, _, _, _, _, _, rfl, a, ra, ma, sa, ta⟩ := one
  obtain ⟨_, _, _, _, _, _, _, rfl, b, rb, mb, sb, tb⟩ := two
  exact Crypto.BlsFpSignBit.ARM64.public_trace agree a b ra rb ma mb sa sb ta tb

theorem ComponentTrace.length_le {g : ChildPoint parent upper actual} {events : List InstructionObservation}
    (path : ComponentTrace g events) : events.length ≤ 513 := by
  obtain ⟨_, _, _, _, _, _, _, rfl, replay, _, _, _, _⟩ := path
  simp only [componentEvents, List.length_append, List.length_singleton, replay.entryProof.event_count,
    replay.child.entry.event_count, replay.child.multiply.event_count, replay.child.tail.event_count,
    replay.encoding.event_count, replay.tail.event_count]
  rw [Crypto.BlsFpMul.ARM64.stepCount]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem ChildPoint.run_with_trace (g : ChildPoint parent upper actual) :
    ∃ after seen, LinkedExecution (imageAt base) actual seen after ∧ ComponentResult g after ∧ ComponentTrace g seen := by
  let c := g.invocation
  obtain ⟨setup, product, keep, nested, childResult, words, written⟩ := c.child_path
  have memory := c.nested_memory written
  have encoded := Crypto.BlsFpSignBit.ARM64.Invocation.sign_result childResult memory
  have returned := Crypto.BlsFpSignBit.ARM64.Invocation.return_facts childResult memory encoded
  obtain ⟨first, write, exit, path⟩ := c.native_path nested childResult encoded returned
  have serial := Crypto.BlsFpSignBit.ARM64.serial_result childResult encoded returned memory
  obtain ⟨after, native, result⟩ := g.relocate _ path.linked serial
  exact ⟨after, _, native, result, first, setup, product, keep, write, exit, words, rfl, path,
    childResult, memory, encoded, returned⟩

theorem ChildPoint.run (g : ChildPoint parent upper actual) :
    ∃ after seen, LinkedExecution (imageAt base) actual seen after ∧ ComponentResult g after := by
  obtain ⟨after, seen, run, result, _⟩ := g.run_with_trace
  exact ⟨after, seen, run, result⟩

end Crypto.BlsFp2SignBit.ARM64
