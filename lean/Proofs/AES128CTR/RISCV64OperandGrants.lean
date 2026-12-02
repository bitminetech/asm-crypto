import Proofs.AES128CTR.RISCV64Fragments

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access Width)

structure DataOperand where
  write : Bool
  base : Reg
  offset : Addr
  width : Width
  deriving DecidableEq

def DataOperand.access (op : DataOperand) (s : CPU) : Access :=
  if op.write then .write (s.reg op.base + op.offset) op.width
  else .read (s.reg op.base + op.offset) op.width

def Op.memoryOperand : Op → Option DataOperand
  | .core (.core (.core (.scalar ⟨.load w _ b off, _⟩))) => some ⟨false, b, off, w⟩
  | .core (.core (.core (.scalar ⟨.store w _ b off, _⟩))) => some ⟨true, b, off, w⟩
  | .loadUnsignedWord _ b off => some ⟨false, b, off, .word⟩
  | _ => none

theorem Op.data_accesses (op : Op) (s : CPU) :
    (op.accesses s).drop 1 = (op.memoryOperand.map (·.access s)).toList := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | scalar i => cases i with | mk o w => cases o <;> rfl
        | sub | lui | jal => rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl

theorem DataOperand.access_of_reg {a : DataOperand} {s t : CPU} (same : t.reg a.base = s.reg a.base) :
    a.access t = a.access s := by unfold DataOperand.access; rw [same]

structure FixedOperands (regs : List Reg) (ops : List Op) : Prop where
  addressRegs : ∀ op ∈ ops, ∀ a, op.memoryOperand = some a → a.base ∈ regs
  keepsRegs : ∀ op ∈ ops, ∀ r ∈ regs, op.registerTarget ≠ some r

def checkFixedOperands (regs : List Reg) (ops : List Op) : Bool :=
  ops.all (fun op =>
    (op.memoryOperand.map (fun a => decide (a.base ∈ regs))).getD true &&
      regs.all (fun r => decide (op.registerTarget ≠ some r)))

theorem FixedOperands.of_check {regs : List Reg} {ops : List Op} (checked : checkFixedOperands regs ops = true) :
    FixedOperands regs ops := by
  have checks (op : Op) (present : op ∈ ops) :
      (op.memoryOperand.map (fun a => decide (a.base ∈ regs))).getD true = true ∧
        regs.all (fun r => decide (op.registerTarget ≠ some r)) = true := by
    have both := List.all_eq_true.mp (show checkFixedOperands regs ops = true from checked) op present
    simpa only [Bool.and_eq_true] using both
  constructor
  · intro op present a shape
    have h := (checks op present).1
    rw [shape] at h
    exact of_decide_eq_true h
  · intro op present r rr
    exact of_decide_eq_true (List.all_eq_true.mp (checks op present).2 r rr)

theorem FixedOperands.keeps {regs : List Reg} {ops : List Op} (closed : FixedOperands regs ops) (s : CPU)
    (r : Reg) (member : r ∈ regs) : (runDecoded ops s).reg r = s.reg r :=
  run_keeps_register ops s r (fun op present => closed.keepsRegs op present r member)

theorem run_permitted_after (ops : List Op) (s : CPU) (a : Access) (allowed : a.permitted s.mem = true) :
    a.permitted (runDecoded ops s).mem = true := by
  induction ops generalizing s with
  | nil => exact allowed
  | cons op rest ih => exact ih (op.step s) (op.permitted_after s a allowed)

theorem DataGrants.of_fixed_operands (ops : List Op) (s : CPU) (regs : List Reg) (closed : FixedOperands regs ops)
    (granted : ∀ op ∈ ops, ∀ a, op.memoryOperand = some a → (a.access s).permitted s.mem = true) :
    DataGrants ops s := by
  induction ops generalizing s with
  | nil => exact True.intro
  | cons op rest ih =>
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧ DataGrants rest (op.step s)
    refine ⟨?_, ?_⟩
    · rw [op.data_accesses]
      cases operand : op.memoryOperand with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Option.toList_some, List.all_cons, List.all_nil, Bool.and_true]
        exact granted op List.mem_cons_self a operand
    · refine ih (op.step s)
        ⟨fun i hit => closed.addressRegs i (List.mem_cons_of_mem _ hit), fun i hit => closed.keepsRegs i (List.mem_cons_of_mem _ hit)⟩ ?_
      intro i hit a operand
      have member := List.mem_cons_of_mem op hit
      have unchanged := op.keeps_register s a.base (closed.keepsRegs op List.mem_cons_self a.base (closed.addressRegs i member a operand))
      rw [a.access_of_reg unchanged]
      exact op.permitted_after s _ (granted i member a operand)

theorem DataGrants.no_memory (ops : List Op) (s : CPU) (memory : ops.filterMap Op.memoryOperand = []) :
    DataGrants ops s := by
  induction ops generalizing s with
  | nil => exact True.intro
  | cons op tail ih =>
    have first : op.memoryOperand = none := by
      cases address : op.memoryOperand with
      | none => rfl
      | some operand => simp [List.filterMap, address] at memory
    have rest : tail.filterMap Op.memoryOperand = [] := by simpa only [List.filterMap, first] using memory
    refine ⟨?_, ih (op.step s) rest⟩
    rw [op.data_accesses, first]
    rfl

theorem DataGrants.of_plane_words (ops : List Op) (s : CPU) (reg : Reg) (start : Nat) (write : Bool)
    (fixed : FixedOperands [reg] ops)
    (shape : ops.filterMap Op.memoryOperand =
      (List.finRange 8).map (fun (i : Fin 8) => ⟨write, reg, BitVec.ofNat 64 (start + 8 * i.val), .double⟩))
    (grants : ∀ i : Fin 8,
      (DataOperand.access ⟨write, reg, BitVec.ofNat 64 (start + 8 * i.val), .double⟩ s).permitted s.mem = true) :
    DataGrants ops s := by
  apply DataGrants.of_fixed_operands _ _ _ fixed
  intro op hit a found
  have listed : a ∈ ops.filterMap Op.memoryOperand := List.mem_filterMap.mpr ⟨op, hit, found⟩
  rw [shape] at listed
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp listed
  exact grants i

end Crypto.AES128CTR.RISCV64
