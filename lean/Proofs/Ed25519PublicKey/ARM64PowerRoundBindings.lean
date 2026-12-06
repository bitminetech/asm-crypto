import Proofs.Ed25519PublicKey.ARM64PowerStack
import Proofs.Ed25519PublicKey.ARM64PointDataFlow

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add address_delta)
open Crypto.Reference.SHA512Block (Word)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Invert (exponent)
open EthLib.Base.ByteOrder (ofLE)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem squareArguments (s : Arm64.State) :
    let entry := squareEntry s
    entry.readReg64 .x0 = s.sp + 32#64 ∧ entry.readReg64 .x1 = s.sp + 32#64 ∧
      entry.readReg64 .x2 = s.sp + 32#64 ∧ entry.sp = s.sp ∧ entry.mem = s.mem := by
  have code : powerSquareArgs = [.addSubImm .W64 .ADD .x0 .sp 32#12 false,
    .addSubImm .W64 .ADD .x1 .sp 32#12 false, .addSubImm .W64 .ADD .x2 .sp 32#12 false] := rfl
  simp (config := {decide := true}) [squareEntry, squareSite, code, linkedBranch, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem productArgumentsFrom (s : Arm64.State) :
    let entry := linkedBranch (runDecoded powerProductArgs s) (304#64 - 116#64)
    entry.readReg64 .x0 = s.sp + 32#64 ∧ entry.readReg64 .x1 = s.sp + 32#64 ∧
      entry.readReg64 .x2 = s.sp ∧ entry.sp = s.sp ∧ entry.mem = s.mem := by
  have code : powerProductArgs = [.addSubImm .W64 .ADD .x0 .sp 32#12 false,
    .addSubImm .W64 .ADD .x1 .sp 32#12 false, .addSubImm .W64 .ADD .x2 .sp 0#12 false] := rfl
  simp (config := {decide := true}) [code, linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem productArguments (s : Arm64.State) :
    let entry := productEntry s
    let before := powerChosen (squared s)
    entry.readReg64 .x0 = before.sp + 32#64 ∧ entry.readReg64 .x1 = before.sp + 32#64 ∧
      entry.readReg64 .x2 = before.sp ∧ entry.sp = before.sp ∧ entry.mem = before.mem :=
  productArgumentsFrom _

private theorem field_memory {s t : Arm64.State} (p : Word) (equal : s.mem = t.mem) :
    fieldAt s p = fieldAt t p := by
  unfold fieldAt
  rw [equal]

def powerInput (s : Arm64.State) : FieldElement := fieldAt s s.sp

theorem power_input_outside_multiplier {s t : Arm64.State}
    (access : FieldAccess .mul t) (destination : t.readReg64 .x0 = s.sp + 32#64)
    (stack : t.sp = s.sp) : ∀ j : Fin 32,
    (runDecoded (fieldOperations .mul) t).mem.cells (s.sp + BitVec.ofNat 64 j.val) =
      t.mem.cells (s.sp + BitVec.ofNat 64 j.val) := by
  intro j
  apply field_outside .mul t access
  · rw [destination, shifted_delta, BitVec.toNat_sub]
    have jval : (BitVec.ofNat 64 j.val).toNat = j.val :=
      Nat.mod_eq_of_lt (by have := j.isLt; omega)
    rw [jval]
    change 32 ≤ (2^64 - 32 + j.val) % 2^64
    rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    have := j.isLt
    omega
  · intro _
    rw [Crypto.X25519.Mul.ARM64.scratch, stack, BitVec.sub_eq_add_neg s.sp, shifted_delta, BitVec.toNat_sub]
    have jval : (BitVec.ofNat 64 j.val).toNat = j.val :=
      Nat.mod_eq_of_lt (by have := j.isLt; omega)
    rw [jval]
    change 64 ≤ (64 + j.val) % 2^64
    rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega

attribute [local irreducible] squareEntry squared productEntry multiplied powerChosen

set_option maxRecDepth 8192 in
private theorem squareInput {base s i} (path : PowerRoundPlacement base s i) :
    SquareBindings s ∧ (squared s).sp = s.sp ∧ powerInput (squared s) = powerInput s := by
  have a := squareArguments s
  have sp : (squared s).sp = s.sp := by
    unfold squared
    exact (field_result .mul _ path.square).stack.trans a.2.2.2.1
  refine ⟨⟨?_, ?_, ?_⟩, sp, ?_⟩
  · rw [a.2.1]
    exact field_memory _ a.2.2.2.2
  · rw [a.2.2.1]
    exact field_memory _ a.2.2.2.2
  · rw [a.1, sp]
  · unfold powerInput
    rw [sp]
    apply fieldAt_agrees
    intro j
    have same := power_input_outside_multiplier path.square a.1 a.2.2.2.1 j
    unfold squared
    exact same.trans (congrArg (fun m : Arm64.Memory => m.cells _) a.2.2.2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem productInput {base s i} (path : PowerRoundPlacement base s i)
    (branch : (powerChosen (squared s)).pc = base + 104#64) :
    ProductBindings s (powerInput s) ∧ (multiplied s).sp = s.sp ∧ powerInput (multiplied s) = powerInput s := by
  have sq := squareInput path
  have args := productArguments s
  have p := path.product branch
  have chosenSP := chosen_stack (squared s)
  have chosenMem := (powerChosen_effect (squared s) i path.probe).2
  have EntrySP : (productEntry s).sp = s.sp := args.2.2.2.1.trans (chosenSP.trans sq.2.1)
  have sp : (multiplied s).sp = s.sp := by
    unfold multiplied
    exact (field_result .mul _ p.field).stack.trans EntrySP
  have out : (productEntry s).readReg64 .x0 = s.sp + 32#64 :=
    args.1.trans (congrArg (· + 32#64) (chosenSP.trans sq.2.1))
  have memory := args.2.2.2.2.trans chosenMem
  refine ⟨⟨?_, ?_, ?_⟩, sp, ?_⟩
  · rw [args.2.1, chosenSP]
    exact field_memory _ memory
  · rw [args.2.2.1, chosenSP]
    exact (field_memory _ memory).trans sq.2.2
  · rw [out, sp]
  · unfold powerInput
    rw [sp]
    have gap (j : Fin 32) := power_input_outside_multiplier p.field out EntrySP j
    have paired : fieldAt (multiplied s) s.sp = fieldAt (squared s) s.sp := by
      apply fieldAt_agrees
      intro j
      unfold multiplied
      exact (gap j).trans (congrArg (fun m : Arm64.Memory => m.cells _) memory)
    exact paired.trans ((congrArg (fieldAt (squared s)) sq.2.1.symm).trans sq.2.2)

set_option maxRecDepth 8192 in
theorem powerRound_keepsInput {base s i} (path : PowerRoundPlacement base s i) :
    powerInput (powerRound base s) = powerInput s := by
  have sq := squareInput path
  have picked : powerInput (powerRoundSelected base s) = powerInput s := by
    unfold powerRoundSelected
    split
    · next yes => exact (productInput path yes).2.2
    · unfold powerInput
      rw [chosen_stack (squared s)]
      exact (field_memory _ (powerChosen_effect (squared s) i path.probe).2).trans sq.2.2
  have finish := latch_frame (powerRoundSelected base s)
  unfold powerRound
  exact (by unfold powerInput; rw [finish.2]; exact field_memory _ finish.1 : _ = powerInput (powerRoundSelected base s)).trans picked

attribute [local irreducible] powerPrefix powerEntered powerRound

set_option maxRecDepth 8192 in
theorem powerPrefix_keepsInput {base s} (path : PowerPlacement base s) (i : Nat) (fits : i ≤ 255) :
    powerInput (powerPrefix base s i) = powerInput (powerEntered s) := by
  induction i with
  | zero => rw [powerPrefix]
  | succ i ih =>
    rw [powerPrefix]
    exact (powerRound_keepsInput (path.rounds ⟨i, by omega⟩)).trans (ih (by omega))

set_option maxRecDepth 8192 in
theorem powerMath_fromInitial {base s} (path : PowerPlacement base s)
    (one : ofLE (powerAccumulator (powerEntered s)) = 1)
    (original : powerInput (powerEntered s) = fieldAt s (s.readReg64 .x1)) :
    PowerMathPlacement base s (fieldAt s (s.readReg64 .x1)) := by
  refine ⟨one, fun i => (squareInput (path.rounds i)).1, ?_⟩
  intro i flag
  have built := path.rounds i
  have branch := (powerRound_takesProduct base _ (exponentRound i) built).mpr flag
  have operands := (productInput built branch).1
  rw [powerPrefix_keepsInput path i.val (by have := i.isLt; omega), original] at operands
  exact operands

private theorem aboveMulKeeps {s t : Arm64.State} (access : FieldAccess .mul t)
    (destination : t.readReg64 .x0 = s.sp + 32#64) (stack : t.sp = s.sp)
    (off : Nat) (above : 64 ≤ off) (limit : off ≤ 1024) :
    let p := s.sp + BitVec.ofNat 64 off
    (runDecoded (fieldOperations .mul) t).mem.cells p = t.mem.cells p := by
  have offNat : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
  apply field_outside .mul t access
  · rw [destination, shifted_delta, BitVec.toNat_sub, offNat]
    change 32 ≤ (2^64 - 32 + off) % 2^64
    rw [show 2^64 - 32 + off = 2^64 + (off - 32) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro _
    rw [Crypto.X25519.Mul.ARM64.scratch, stack, BitVec.sub_eq_add_neg s.sp, shifted_delta,
      BitVec.toNat_sub, offNat]
    change 64 ≤ (64 + off) % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerRound_keepsAbove {base s i} (path : PowerRoundPlacement base s i)
    (off : Nat) (above : 64 ≤ off) (limit : off ≤ 1024) :
    let p := s.sp + BitVec.ofNat 64 off
    (powerRound base s).mem.cells p = s.mem.cells p := by
  let p := s.sp + BitVec.ofNat 64 off
  have a := squareArguments s
  have squaredSP : (squared s).sp = s.sp := (squareInput path).2.1
  have squareMem : (squared s).mem.cells p = s.mem.cells p := by
    unfold squared
    exact (aboveMulKeeps path.square a.1 a.2.2.2.1 off above limit).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) a.2.2.2.2)
  have chosenMem := (powerChosen_effect (squared s) i path.probe).2
  have chosenSP := (chosen_stack (squared s)).trans squaredSP
  have chooseMem : (powerRoundSelected base s).mem.cells p = s.mem.cells p := by
    unfold powerRoundSelected
    split
    · next taken =>
      have args := productArguments s
      have out : (productEntry s).readReg64 .x0 = s.sp + 32#64 := args.1.trans (congrArg (· + 32#64) chosenSP)
      have same := args.2.2.2.1.trans chosenSP
      unfold multiplied
      exact (aboveMulKeeps (path.product taken).field out same off above limit).trans
        ((congrArg (fun m : Arm64.Memory => m.cells p) (args.2.2.2.2.trans chosenMem)).trans squareMem)
    · exact (congrArg (fun m : Arm64.Memory => m.cells p) chosenMem).trans squareMem
  unfold powerRound
  exact (congrArg (fun m : Arm64.Memory => m.cells p) (latch_frame (powerRoundSelected base s)).1).trans chooseMem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerPrefix_keepsAbove {base s} (place : PowerPlacement base s)
    (n : Nat) (fits : n ≤ 255) (off : Nat) (above : 64 ≤ off) (limit : off ≤ 1024) :
    let p := (powerEntered s).sp + BitVec.ofNat 64 off
    (powerPrefix base s n).mem.cells p = (powerEntered s).mem.cells p := by
  induction n with
  | zero => rw [powerPrefix]
  | succ n ih =>
    rw [powerPrefix]
    have current := powerRound_keepsAbove (place.rounds ⟨n, by omega⟩) off above limit
    have sp := powerPrefix_stack place n (by omega)
    rw [sp] at current
    exact current.trans (ih (by omega))

end Crypto.Ed25519.PublicKey.ARM64
