import Proofs.Ed25519PublicKey.RISCV64PointCallSchedule
import Proofs.Ed25519PublicKey.LiteralPool

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Add (FieldElement)
open Crypto.Ed25519.PublicKey (linkedTwiceCoefficient)

private def callOperands (call : PointCall) : List DataArg :=
  call.destination :: call.left :: (match call.right with | .data arg => [arg] | .twiceCoefficient => [])

def PointOperation.slots (f : PointOperation) : List DataArg :=
  (List.range f.callCount).flatMap (fun i => callOperands (f.callAt i))

theorem callSlots (f : PointOperation) (i : Fin f.callCount) :
    let call := f.callAt i.val
    call.destination ∈ f.slots ∧ call.left ∈ f.slots ∧
      ∀ arg, call.right = .data arg → arg ∈ f.slots := by
  let call := f.callAt i.val
  have member (arg : DataArg) (here : arg ∈ callOperands call) : arg ∈ f.slots := by
    exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, here⟩
  change call.destination ∈ f.slots ∧ call.left ∈ f.slots ∧
    ∀ arg, call.right = .data arg → arg ∈ f.slots
  refine ⟨member _ (by simp [callOperands]), member _ (by simp [callOperands]), ?_⟩
  intro arg eq
  apply member
  simp [callOperands, eq]

structure PointSlots (f : PointOperation) (s : CPU) : Prop where
  disjoint : ∀ a ∈ f.slots, ∀ b ∈ f.slots, a ≠ b → ∀ j : Fin 32,
    32 ≤ (a.address s + BitVec.ofNat 64 j.val - b.address s).toNat
  stack : ∀ a ∈ f.slots, ∀ j : Fin 32,
    64 ≤ (a.address s + BitVec.ofNat 64 j.val - (s.reg 2#5 - 64#64)).toNat

private theorem address_stable (f : PointOperation) (base : Addr) (s : CPU)
    (steps : PointCallSchedule f base s) (arg : DataArg) (n : Nat) (bound : n ≤ f.callCount) :
    arg.address (fieldCallsRun f s n) = arg.address s := by
  have holds : fieldKeeps arg.base := by cases arg <;> simp [fieldKeeps, DataArg.base]
  rw [DataArg.address, DataArg.address, steps.keeps n bound arg.base holds]

def stackPoint (s : CPU) (off : Nat) : Crypto.Ed25519.PublicKey.PointWords :=
  ⟨fieldAt s ((DataArg.stack off).address s), fieldAt s ((DataArg.stack (off + 32)).address s),
    fieldAt s ((DataArg.stack (off + 64)).address s), fieldAt s ((DataArg.stack (off + 96)).address s)⟩

theorem stackPoint_eq (s : CPU) (off : Nat) :
    stackPoint s off = pointAt s (s.reg 2#5 + BitVec.ofNat 64 off) := by
  simp only [stackPoint, pointAt, DataArg.address, DataArg.base, DataArg.offset, BitVec.ofNat_add,
    BitVec.add_assoc]

def fieldWritten (f : PointOperation) (s : CPU) (i : Nat) : FieldElement :=
  fieldAt (fieldCallsRun f s (i + 1)) ((f.callAt i).destination.address s)

def fieldHistory (f : PointOperation) (s : CPU) (slot : DataArg) : Nat → FieldElement
  | 0 => fieldAt s (slot.address s)
  | n + 1 =>
    if slot = (f.callAt n).destination then fieldWritten f s n else fieldHistory f s slot n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem fieldHistory_exact (f : PointOperation) (base : Addr) (s : CPU)
    (layout : PointSlots f s) (steps : PointCallSchedule f base s)
    (slot : DataArg) (visible : slot ∈ f.slots) (n : Nat) (bound : n ≤ f.callCount) :
    fieldAt (fieldCallsRun f s n) (slot.address s) = fieldHistory f s slot n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin f.callCount := ⟨n, by omega⟩
    let next := fieldCallsRun f s (n + 1)
    let mid := fieldCallsRun f s n
    let call := f.callAt n
    have run := steps.steps i
    have dst : call.destination.address mid = call.destination.address s :=
      address_stable f base s steps _ n (by omega)
    have sp : mid.reg 2#5 = s.reg 2#5 := steps.keeps n (by omega) _ (.inl rfl)
    by_cases changed : slot = call.destination
    · simp only [fieldHistory, fieldWritten, show slot = (f.callAt n).destination from changed, if_true]
    · rw [fieldHistory, if_neg changed, ← ih (by omega)]
      apply fieldAt_agrees mid next (slot.address s)
      intro j
      apply run.untouched
      · rw [dst]
        exact layout.disjoint slot visible call.destination (callSlots f i).1 changed j
      · intro _
        rw [sp]
        exact layout.stack slot visible j

structure CoefficientReads (f : PointOperation) (s : CPU) : Prop where
  coeff : ∀ i : Fin f.callCount, (f.callAt i.val).right = .twiceCoefficient →
    fieldAt (fieldCallsRun f s i.val) (coefficientArgument (f.callAt i.val) (fieldCallsRun f s i.val)) =
      linkedTwiceCoefficient

def historyRight (f : PointOperation) (s : CPU) (i : Nat) : FieldElement :=
  match (f.callAt i).right with
  | .data slot => fieldHistory f s slot i
  | .twiceCoefficient => linkedTwiceCoefficient

theorem fieldHistory_call (f : PointOperation) (base : Addr) (s : CPU)
    (layout : PointSlots f s) (steps : PointCallSchedule f base s)
    (literal : CoefficientReads f s) (i : Fin f.callCount) :
    let call := f.callAt i.val
    call.operation.reference (fieldHistory f s call.left i.val) (historyRight f s i.val) (fieldWritten f s i.val) := by
  let call := f.callAt i.val
  let mid := fieldCallsRun f s i.val
  let next := fieldCallsRun f s (i.val + 1)
  have result := (steps.steps i).value
  have dst : call.destination.address mid = call.destination.address s :=
    address_stable f base s steps _ i.val (by omega)
  have normalizedLeft : fieldAt mid (call.left.address mid) = fieldHistory f s call.left i.val := by
    rw [address_stable f base s steps _ _ (by omega)]
    exact fieldHistory_exact f base s layout steps call.left (callSlots f i).2.1 _ (by omega)
  have normalizedRight : fieldAt mid (argumentRight call mid) = historyRight f s i.val := by
    cases rhs : call.right with
    | data slot =>
      unfold argumentRight historyRight
      rw [show (f.callAt i.val).right = .data slot from rhs]
      change fieldAt mid (slot.address mid) = _
      rw [address_stable f base s steps _ _ (by omega)]
      exact fieldHistory_exact f base s layout steps slot ((callSlots f i).2.2 _ rhs) _ (by omega)
    | twiceCoefficient =>
      unfold argumentRight historyRight
      rw [show (f.callAt i.val).right = .twiceCoefficient from rhs]
      exact literal.coeff i rhs
  change call.operation.reference (fieldAt mid (call.left.address mid)) (fieldAt mid (argumentRight call mid))
    (fieldAt next (call.destination.address mid)) at result
  rw [normalizedLeft, normalizedRight, dst] at result
  exact result

def lastWrite (f : PointOperation) (slot : DataArg) : Nat → Option Nat
  | 0 => none
  | n + 1 => if slot = (f.callAt n).destination then some n else lastWrite f slot n

private def savedValue (f : PointOperation) (s : CPU) (slot : DataArg) : Option Nat → FieldElement
  | none => fieldAt s (slot.address s)
  | some index => fieldWritten f s index

theorem fieldHistory_lastWrite (f : PointOperation) (s : CPU) (slot : DataArg) (n : Nat) :
    fieldHistory f s slot n = savedValue f s slot (lastWrite f slot n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fieldHistory, lastWrite]
    split <;> simp_all [savedValue]

private def savedRight (f : PointOperation) (s : CPU) (i : Nat) : FieldElement :=
  match (f.callAt i).right with
  | .data slot => savedValue f s slot (lastWrite f slot i)
  | .twiceCoefficient => linkedTwiceCoefficient

theorem savedCall (f : PointOperation) (base : Addr) (s : CPU)
    (layout : PointSlots f s) (steps : PointCallSchedule f base s)
    (literal : CoefficientReads f s) (i : Fin f.callCount) :
    let call := f.callAt i.val
    call.operation.reference (savedValue f s call.left (lastWrite f call.left i.val))
      (savedRight f s i.val) (fieldWritten f s i.val) := by
  have run := fieldHistory_call f base s layout steps literal i
  have right : historyRight f s i.val = savedRight f s i.val := by
    unfold historyRight savedRight
    cases (f.callAt i.val).right with
    | data slot => exact fieldHistory_lastWrite f s slot i.val
    | twiceCoefficient => rfl
  dsimp only at run ⊢
  rw [← fieldHistory_lastWrite, ← right]
  exact run

end Crypto.Ed25519.PublicKey.RISCV64
