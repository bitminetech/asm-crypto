import Proofs.Ed25519FePow.ARM64Replay
import Proofs.Ed25519PublicKey.ARM64PowerRoundBindings

namespace Crypto.Ed25519.FePow.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Ed25519.PublicKey.ARM64
  (fieldAt fieldAt_agrees field_result latch_frame linkedBranch powerInput power_input_outside_multiplier)
open Crypto.X25519.Add (FieldElement)
open EthLib.Base.ByteOrder (ofLE)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem call_arguments (s : Arm64.State) (right : BitVec 12) (disp : Word) :
    let code : List Arm64.Instr := [.addSubImm .W64 .ADD .x0 .sp 32#12 false,
      .addSubImm .W64 .ADD .x1 .sp 32#12 false, .addSubImm .W64 .ADD .x2 .sp right false]
    let entry := linkedBranch (runDecoded code s) disp
    entry.readReg64 .x0 = s.sp + 32#64 ∧ entry.readReg64 .x1 = s.sp + 32#64 ∧
      entry.readReg64 .x2 = s.sp + right.zeroExtend 64 ∧ entry.sp = s.sp ∧ entry.mem = s.mem := by
  simp (config := {decide := true}) [linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem same_field {s t : Arm64.State} (p : Word) (mem : s.mem = t.mem) :
    fieldAt s p = fieldAt t p := by
  unfold fieldAt
  rw [mem]

attribute [local irreducible] squareEntry squared productEntry multiplied powerChosen

set_option maxRecDepth 8192 in
private theorem square_inputs {base s index e} (placement : PowerRoundPlacement base s index e) :
    SquareInputs s ∧ (squared s).sp = s.sp ∧ powerInput (squared s) = powerInput s := by
  have args : let entry := squareEntry s
      entry.readReg64 .x0 = s.sp + 32#64 ∧ entry.readReg64 .x1 = s.sp + 32#64 ∧
        entry.readReg64 .x2 = s.sp + 32#64 ∧ entry.sp = s.sp ∧ entry.mem = s.mem := by
    unfold squareEntry
    exact call_arguments s 32#12 _
  have stack : (squared s).sp = s.sp := by
    unfold squared
    exact (field_result .mul _ placement.square).stack.trans args.2.2.2.1
  refine ⟨⟨placement.square, ?_, ?_, ?_⟩, stack, ?_⟩
  · rw [args.2.1]
    exact same_field _ args.2.2.2.2
  · rw [args.2.2.1]
    exact same_field _ args.2.2.2.2
  · rw [args.1, powerAccumulator, stack]
  · unfold powerInput
    rw [stack]
    apply fieldAt_agrees
    intro byte
    have kept := power_input_outside_multiplier placement.square args.1 args.2.2.2.1 byte
    unfold squared
    exact kept.trans (congrArg (fun m : Arm64.Memory => m.cells _) args.2.2.2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem product_inputs {base s index e} (placement : PowerRoundPlacement base s index e)
    (taken : (powerChosen (squared s)).pc = base + 104#64) :
    ProductInputs s (powerInput s) ∧ (multiplied s).sp = s.sp ∧ powerInput (multiplied s) = powerInput s := by
  let before := powerChosen (squared s)
  have args : let entry := productEntry s
      entry.readReg64 .x0 = before.sp + 32#64 ∧ entry.readReg64 .x1 = before.sp + 32#64 ∧
        entry.readReg64 .x2 = before.sp ∧ entry.sp = before.sp ∧ entry.mem = before.mem := by
    unfold productEntry
    simpa using call_arguments before 0#12 (BitVec.ofNat 64 multiplierOffset - 116#64)
  have squaredView := square_inputs placement
  have beforeSP : before.sp = (squared s).sp := probe_keeps_stack (squared s)
  have beforeMemory : before.mem = (squared s).mem := (power_chosen _ index e placement.probe).2
  have result := placement.product taken
  have stack := args.2.2.2.1.trans (beforeSP.trans squaredView.2.1)
  have outSP : (multiplied s).sp = s.sp := by
    unfold multiplied
    exact (field_result .mul _ result.field).stack.trans stack
  have output : (productEntry s).readReg64 .x0 = s.sp + 32#64 :=
    args.1.trans (congrArg (· + 32#64) (beforeSP.trans squaredView.2.1))
  have memory := args.2.2.2.2.trans beforeMemory
  refine ⟨⟨result.field, ?_, ?_, ?_⟩, outSP, ?_⟩
  · rw [args.2.1, beforeSP]
    exact same_field _ memory
  · rw [args.2.2.1, beforeSP]
    exact (same_field _ memory).trans squaredView.2.2
  · rw [output, powerAccumulator, outSP]
  · unfold powerInput
    rw [outSP]
    have same : fieldAt (multiplied s) s.sp = fieldAt (squared s) s.sp := by
      apply fieldAt_agrees
      intro byte
      have kept := power_input_outside_multiplier result.field output stack byte
      unfold multiplied
      exact kept.trans (congrArg (fun m : Arm64.Memory => m.cells _) memory)
    exact same.trans ((congrArg (fieldAt (squared s)) squaredView.2.1.symm).trans squaredView.2.2)

set_option maxRecDepth 8192 in
theorem round_keeps_input {base s index e} (placement : PowerRoundPlacement base s index e) :
    powerInput (powerRound base s) = powerInput s := by
  have picked : powerInput (selected base s) = powerInput s := by
    unfold selected
    split
    · next taken => exact (product_inputs placement taken).2.2
    · unfold powerInput
      rw [probe_keeps_stack (squared s)]
      exact (same_field _ (power_chosen _ index e placement.probe).2).trans (square_inputs placement).2.2
  have sameCode : powerLatch = Crypto.Ed25519.PublicKey.ARM64.powerLatch := rfl
  have finish := latch_frame (selected base s)
  unfold powerRound
  rw [sameCode]
  exact (by unfold powerInput; rw [finish.2]; exact same_field _ finish.1 :
      _ = powerInput (selected base s)).trans picked

theorem loop_inputs (base : Word) (start : Arm64.State) (e : Nat)
    (initial : ofLE (powerAccumulator start) = 1)
    (rounds : ∀ (n : Nat) (bound : n < 255),
      PowerRoundPlacement base (powerLoop base start n) ⟨254 - n, by omega⟩ e) :
    RoundInputs base start (powerInput start) e := by
  have keep (n : Nat) (bound : n ≤ 255) : powerInput (powerLoop base start n) = powerInput start := by
    induction n with
    | zero => rfl
    | succ n ih => exact (round_keeps_input (rounds n (by omega))).trans (ih (by omega))
  refine ⟨initial, fun n cut => (square_inputs (rounds n cut)).1,
    fun n cut => (rounds n cut).squaredPC, fun n cut => (rounds n cut).probe, ?_⟩
  intro n cut bit
  let s := powerLoop base start n
  have ready := rounds n cut
  have choice := power_chosen (squared s) ⟨254 - n, by omega⟩ e ready.probe
  have taken : (powerChosen (squared s)).pc = base + 104#64 := by
    rw [choice.1, ready.squaredPC, show e.testBit (254 - n) = true from bit, if_pos rfl, BitVec.add_assoc]
    rfl
  have operands := (product_inputs ready taken).1
  rw [keep n (by omega)] at operands
  exact operands

end Crypto.Ed25519.FePow.ARM64
