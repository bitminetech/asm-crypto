import Proofs.P256PointLoad.ARMSlots

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModMul (radix)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

inductive Operand where
  | slot (slot : Slot)
  | encoding
  | curveCoefficient
  deriving DecidableEq

def Operand.argument : Operand → FieldAddress
  | .slot position => position.argument
  | .encoding => .constant 72
  | .curveCoefficient => .coefficient

def SlotValues := Slot → Option Nat

def setSlot (known : SlotValues) (target : Slot) (value : Nat) : SlotValues :=
  fun slot => if slot = target then some value else known slot

def valueOf (known : SlotValues) : Operand → Option Nat
  | .slot slot => known slot
  | .encoding => some (radix ^ 2 % prime)
  | .curveCoefficient => some (montgomery coefficient)

def SlotValues.Holds (s : State) (known : SlotValues) : Prop :=
  ∀ slot value, known slot = some value → (slotWords s slot).value = value ∧ value < prime

structure PlannedCall where
  operation : FieldOp
  target : Slot
  lhs : Operand
  rhs : Operand
  deriving DecidableEq

def plan : Fin 9 → PlannedCall
  | 0 => ⟨.mul, .pointX, .slot .localX, .encoding⟩
  | 1 => ⟨.mul, .pointY, .slot .localY, .encoding⟩
  | 2 => ⟨.mul, .rightSide, .slot .pointX, .slot .pointX⟩
  | 3 => ⟨.mul, .localX, .slot .rightSide, .slot .pointX⟩
  | 4 => ⟨.add, .temporary, .slot .pointX, .slot .pointX⟩
  | 5 => ⟨.add, .localY, .slot .temporary, .slot .pointX⟩
  | 6 => ⟨.sub, .rightSide, .slot .localX, .slot .localY⟩
  | 7 => ⟨.add, .localX, .slot .rightSide, .curveCoefficient⟩
  | 8 => ⟨.mul, .temporary, .slot .pointY, .slot .pointY⟩

def nativeCall (i : Fin 9) : FieldCall := fieldCalls[i.val]'(by exact i.isLt)

private theorem native_member (i : Fin 9) : nativeCall i ∈ fieldCalls := by
  unfold nativeCall
  exact List.getElem_mem _

private theorem native_plan : ∀ i : Fin 9,
    (nativeCall i).operation = (plan i).operation ∧ (nativeCall i).output = (plan i).target.argument ∧
    (nativeCall i).lhs = (plan i).lhs.argument ∧ (nativeCall i).rhs = (plan i).rhs.argument := by decide +kernel

private theorem coefficient_site : ∀ i : Fin 9,
    ((plan i).lhs = .curveCoefficient ∨ (plan i).rhs = .curveCoefficient) → (nativeCall i).first = 364 := by
  decide +kernel

private theorem operand_value {base : BitVec 64} {c : Invocation base} {s : State} (engine : Engine c s)
    {known : SlotValues} (valid : known.Holds s) (operand : Operand) {value : Nat}
    (someValue : valueOf known operand = some value)
    (site : operand = .curveCoefficient → s.pc = base + 364#64) :
    (readLimbs s.mem (argumentAt s operand.argument)).value = value ∧ value < PointLoad.prime := by
  cases operand with
  | slot slot =>
    rw [Operand.argument, ← slot_address]
    exact valid slot value someValue
  | encoding =>
    have same := engine.shared (tableAt base) (by simp [protectedInputs])
    have words := read_limbs_on c.constants.valid same 72 (by change 72 + 32 ≤ 304; decide)
    have physical : readLimbs s.mem (s.readReg64 .x28 + 72#64) = encodingWords := by
      rw [engine.table]
      simpa only [BitVec.ofNat_eq_ofNat, c.encoding] using words
    cases Option.some.inj someValue
    change (readLimbs s.mem (s.readReg64 .x28 + 72#64)).value = radix ^ 2 % prime ∧ radix ^ 2 % prime < prime
    exact ⟨(congrArg Words.value physical).trans encoding_words_value, encoding_words_range⟩
  | curveCoefficient =>
    have same := engine.shared (tableAt base) (by simp [protectedInputs])
    have words := read_limbs_on c.constants.valid same 272 (by change 272 + 32 ≤ 304; decide)
    have address : s.pc + 0x10ec#64 = (tableAt base).base + 272#64 := by
      rw [site rfl]
      unfold tableAt
      simp only [BitVec.add_assoc]
      rfl
    have physical : readLimbs s.mem (s.pc + 0x10ec#64) = coefficientWords := by
      rw [address]
      simpa only [BitVec.ofNat_eq_ofNat, c.coefficient] using words
    cases Option.some.inj someValue
    change (readLimbs s.mem (s.pc + 0x10ec#64)).value = montgomery coefficient ∧ montgomery coefficient < prime
    exact ⟨(congrArg Words.value physical).trans coefficient_words_value, coefficient_words_range⟩

theorem value_range (operation : FieldOp) (left right : Nat) :
    fieldValue operation prime left right < prime := by
  cases operation
  · exact product_range left right
  · exact Nat.mod_lt _ primePositive
  · exact Nat.mod_lt _ primePositive

structure ArithmeticState {base : BitVec 64} (c : Invocation base) (s : State) (known : SlotValues) : Prop where
  engine : Engine c s
  slots : known.Holds s

theorem planned_call {base : BitVec 64} {c : Invocation base} {s : State} {known : SlotValues}
    (state : ArithmeticState c s known) (i : Fin 9)
    (site : s.pc = base + BitVec.ofNat 64 (nativeCall i).first) {a b : Nat}
    (left : valueOf known (plan i).lhs = some a) (right : valueOf known (plan i).rhs = some b) :
    ∃ t, LinkedExecution (imageAt base) s (fieldEvents (nativeCall i) s) t ∧ t.pc = base + BitVec.ofNat 64 ((nativeCall i).first + 20) ∧
      ArithmeticState c t (setSlot known (plan i).target (fieldValue (plan i).operation prime a b)) ∧
        t = fieldRun (nativeCall i).operation (fieldEntered (nativeCall i) s) := by
  have ⟨operation, output, lhs, rhs⟩ := native_plan i
  have readLeft := operand_value state.engine state.slots (plan i).lhs left (by
    intro eq
    rw [site, coefficient_site i (.inl eq)])
  have readRight := operand_value state.engine state.slots (plan i).rhs right (by
    intro eq
    rw [site, coefficient_site i (.inr eq)])
  have leftBound : (readLimbs s.mem (argumentAt s (nativeCall i).lhs)).value < prime := by
    rw [lhs, readLeft.1]
    exact readLeft.2
  have rightBound : (readLimbs s.mem (argumentAt s (nativeCall i).rhs)).value < prime := by
    rw [rhs, readRight.1]
    exact readRight.2
  obtain ⟨word, native, effect, remains⟩ := engine_field_call c (nativeCall i) s state.engine (native_member i) site leftBound rightBound
  have result : word.value = fieldValue (plan i).operation prime a b := by
    rw [effect.value, operation, lhs, rhs, readLeft.1, readRight.1]
    exact congrArg (fun p => fieldValue (plan i).operation p a b) state.engine.constants.prime
  have written := effect.memory
  rw [output] at written
  have registers : EngineRegisters s (fieldRun (nativeCall i).operation (fieldEntered (nativeCall i) s)) :=
    ⟨effect.input, effect.output, effect.pool, effect.stack, effect.running⟩
  refine ⟨_, native, effect.returnPC, ⟨remains, ?_⟩, rfl⟩
  intro slot value initialized
  have evaluated := slot_after_write state.engine registers (plan i).target slot word written
  by_cases hit : slot = (plan i).target
  · simp only [setSlot, if_pos hit, Option.some.injEq] at initialized
    subst value
    rw [evaluated, if_pos hit, result]
    exact ⟨rfl, value_range ..⟩
  · simp only [setSlot, if_neg hit] at initialized
    rw [evaluated, if_neg hit]
    exact state.slots _ _ initialized

end Crypto.P256.PointLoad.ARM64
