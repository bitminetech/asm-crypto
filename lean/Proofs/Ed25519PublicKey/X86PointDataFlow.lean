import Proofs.Ed25519PublicKey.X86PointFieldEffect
import Proofs.Ed25519PublicKey.X86PointCoreReplay
import Proofs.Ed25519PublicKey.RISCV64PointDataFlow

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline

open Crypto.Ed25519.PublicKey.RISCV64 (DataArg PointOperation PointCall callSlots)
open Crypto.X25519.Add (FieldElement)
structure PointSlots (op : PointOperation) (initial : Cpu) : Prop where
  disjoint : ∀ a ∈ op.slots, ∀ b ∈ op.slots, a ≠ b → ∀ j : Fin 32,
    32 ≤ (fieldArgument a initial + BitVec.ofNat 64 j.val - fieldArgument b initial).toNat
  link : ∀ a ∈ op.slots, ∀ j : Fin 32,
    8 ≤ (fieldArgument a initial + BitVec.ofNat 64 j.val - (initial.regs.get .rsp - 8#64)).toNat
  scratch : ∀ a ∈ op.slots, ∀ j : Fin 32,
    64 ≤ (fieldArgument a initial + BitVec.ofNat 64 j.val - (initial.regs.get .rsp - 80#64)).toNat

def fieldWritten (op : PointOperation) (s : Cpu) (i : Nat) : FieldElement :=
  fieldAt (pointFieldPrefix op s (i + 1)) (fieldArgument (op.callAt i).destination (pointOperands op s))

def fieldHistory (op : PointOperation) (s : Cpu) (slot : DataArg) : Nat → FieldElement
  | 0 => fieldAt (pointOperands op s) (fieldArgument slot (pointOperands op s))
  | n + 1 =>
    if slot = (op.callAt n).destination then fieldWritten op s n else fieldHistory op s slot n

theorem pointCallCount (op : PointOperation) : (pointCallList op).length = op.callCount := by cases op <;> rfl

theorem callAt_eq (op : PointOperation) (i : Fin (pointCallList op).length) :
    callAt op i = op.callAt i.val := by
  cases op <;> simp [callAt, PointOperation.callAt, pointCallList]

theorem prefix_succ (op : PointOperation) (s : Cpu) (i : Fin (pointCallList op).length) :
    pointFieldPrefix op s (i.val + 1) = fieldCallReturned op i (pointFieldPrefix op s i.val) := by
  rw [pointFieldPrefix, dif_pos i.isLt]

structure PointDataPlacement (op : PointOperation) (s : Cpu) : Prop where
  read : ∀ i : Fin (pointCallList op).length,
    PointOperandAccess (callAt op i) (pointFieldPrefix op s i.val) (fieldCalled op i (pointFieldPrefix op s i.val))

private theorem stepView {op base authority s} (place : PointCorePlacement op base authority s)
    (access : PointDataPlacement op s) (i : Fin (pointCallList op).length) :
    PointFieldView (op.callAt i.val) (pointFieldPrefix op s i.val) (pointFieldPrefix op s (i.val + 1)) := by
  rw [prefix_succ, ← callAt_eq op i]
  exact pointField_result (place.calls i) (access.read i)

theorem prefix_keeps {op base authority s} (place : PointCorePlacement op base authority s) (access : PointDataPlacement op s) (n : Nat)
    (bound : n ≤ (pointCallList op).length) :
    (pointFieldPrefix op s n).regs.get .rsp = (pointOperands op s).regs.get .rsp ∧
      (pointFieldPrefix op s n).regs.get .rbx = (pointOperands op s).regs.get .rbx := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have prior := ih (by omega)
    have next := stepView place access ⟨n, by omega⟩
    exact ⟨next.stack.trans prior.1, next.result.trans prior.2⟩

theorem argument_stable {op base authority s} (place : PointCorePlacement op base authority s)
    (access : PointDataPlacement op s)
    (n : Nat) (bound : n ≤ (pointCallList op).length) (slot : DataArg) :
    fieldArgument slot (pointFieldPrefix op s n) = fieldArgument slot (pointOperands op s) := by
  obtain ⟨stack, result⟩ := prefix_keeps place access n bound
  cases slot <;> simp only [fieldArgument, stack, result]

set_option maxRecDepth 8192 in
theorem fieldHistory_exact {op base authority s} (place : PointCorePlacement op base authority s)
    (access : PointDataPlacement op s)
    (layout : PointSlots op (pointOperands op s)) (slot : DataArg) (visible : slot ∈ op.slots)
    (n : Nat) (bound : n ≤ (pointCallList op).length) :
    fieldAt (pointFieldPrefix op s n) (fieldArgument slot (pointOperands op s)) = fieldHistory op s slot n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin (pointCallList op).length := ⟨n, by omega⟩
    have run := stepView place access i
    let call := op.callAt n
    have dst := argument_stable place access n (by omega) call.destination
    have sp := (prefix_keeps place access n (by omega)).1
    by_cases changed : slot = call.destination
    · simp only [fieldHistory, fieldWritten, show slot = (op.callAt n).destination from changed, if_true]
    · rw [fieldHistory, if_neg changed, ← ih (by omega)]
      apply fieldAt_agrees
      intro j
      apply run.outside
      · rw [dst]
        let i' : Fin op.callCount := ⟨n, by simpa only [pointCallCount op] using (show n < (pointCallList op).length from i.isLt)⟩
        have member : call.destination ∈ op.slots := by simpa only [i', call] using (callSlots op i').1
        exact layout.disjoint slot visible call.destination member changed j
      · rw [sp]
        exact layout.link slot visible j
      · intro _
        rw [sp]
        exact layout.scratch slot visible j

structure CoefficientReads (op : PointOperation) (s : Cpu) : Prop where
  coeff : ∀ i : Fin (pointCallList op).length, (op.callAt i.val).right = .twiceCoefficient →
    fieldAt (pointFieldPrefix op s i.val) (rightArgument (op.callAt i.val) (pointFieldPrefix op s i.val)) =
      linkedTwiceCoefficient

def historyRight (op : PointOperation) (s : Cpu) (i : Nat) : FieldElement :=
  match (op.callAt i).right with
  | .data slot => fieldHistory op s slot i
  | .twiceCoefficient => linkedTwiceCoefficient

theorem fieldHistory_call {op base authority s} (place : PointCorePlacement op base authority s)
    (access : PointDataPlacement op s)
    (layout : PointSlots op (pointOperands op s)) (literal : CoefficientReads op s)
    (i : Fin (pointCallList op).length) :
    let call := op.callAt i.val
    fieldReference call.operation (fieldHistory op s call.left i.val) (historyRight op s i.val)
      (fieldWritten op s i.val) := by
  let call := op.callAt i.val
  let mid := pointFieldPrefix op s i.val
  let i' : Fin op.callCount := ⟨i.val, by simpa only [pointCallCount op] using i.isLt⟩
  have value := (stepView place access i).value
  have dst := argument_stable place access i.val (by omega) call.destination
  have left : fieldAt mid (fieldArgument call.left mid) = fieldHistory op s call.left i.val := by
    rw [argument_stable place access _ (by omega)]
    have member : call.left ∈ op.slots := by simpa only [i', call] using (callSlots op i').2.1
    exact fieldHistory_exact place access layout call.left member _ (by omega)
  have right : fieldAt mid (rightArgument call mid) = historyRight op s i.val := by
    cases rhs : call.right with
    | data slot =>
      unfold rightArgument historyRight
      rw [show (op.callAt i.val).right = .data slot from rhs]
      change fieldAt mid (fieldArgument slot mid) = _
      rw [argument_stable place access _ (by omega)]
      have rh : (op.callAt i'.val).right = .data slot := by simpa only [i', call] using rhs
      exact fieldHistory_exact place access layout slot ((callSlots op i').2.2 _ rh) _ (by omega)
    | twiceCoefficient =>
      unfold historyRight
      rw [show (op.callAt i.val).right = .twiceCoefficient from rhs]
      exact literal.coeff i rhs
  change fieldReference call.operation (fieldAt mid (fieldArgument call.left mid))
    (fieldAt mid (rightArgument call mid))
    (fieldAt (pointFieldPrefix op s (i.val + 1)) (fieldArgument call.destination mid)) at value
  rw [left, right, dst] at value
  exact value

open Crypto.Ed25519.PublicKey.RISCV64 (lastWrite)

def savedValue (op : PointOperation) (s : Cpu) (slot : DataArg) : Option Nat → FieldElement
  | none => fieldAt (pointOperands op s) (fieldArgument slot (pointOperands op s))
  | some index => fieldWritten op s index

theorem fieldHistory_lastWrite (op : PointOperation) (s : Cpu) (slot : DataArg) (n : Nat) :
    fieldHistory op s slot n = savedValue op s slot (lastWrite op slot n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fieldHistory, lastWrite]
    split <;> simp_all [savedValue]

def savedRight (op : PointOperation) (s : Cpu) (i : Nat) : FieldElement :=
  match (op.callAt i).right with
  | .data slot => savedValue op s slot (lastWrite op slot i)
  | .twiceCoefficient => linkedTwiceCoefficient

theorem savedCall {op base authority s} (place : PointCorePlacement op base authority s)
    (access : PointDataPlacement op s)
    (layout : PointSlots op (pointOperands op s)) (literal : CoefficientReads op s)
    (i : Fin (pointCallList op).length) :
    let call := op.callAt i.val
    fieldReference call.operation (savedValue op s call.left (lastWrite op call.left i.val))
      (savedRight op s i.val) (fieldWritten op s i.val) := by
  have run := fieldHistory_call place access layout literal i
  have right : historyRight op s i.val = savedRight op s i.val := by
    unfold historyRight savedRight
    cases (op.callAt i.val).right with
    | data slot => exact fieldHistory_lastWrite op s slot i.val
    | twiceCoefficient => rfl
  dsimp only at run ⊢
  rw [← fieldHistory_lastWrite, ← right]
  exact run

end Crypto.Ed25519.PublicKey.X86_64
