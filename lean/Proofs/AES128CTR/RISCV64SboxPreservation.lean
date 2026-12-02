import Proofs.AES128CTR.RISCV64SboxFrame
import Proofs.RISCV64.RegisterFrame

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.ARM64.Imported (region_store_delta write64_cells_outside)

private def keepsRegister (r : Reg) : Op → Bool
  | .core (.core (.core (.scalar op))) => op.op.destination != some r
  | .xorImmediate dst _ _ => dst != r
  | .branchNonnegative .. => true
  | _ => false

private theorem kept_register (s : CPU) (r : Reg) (instruction : Op)
    (keeps : keepsRegister r instruction = true) : (instruction.step s).reg r = s.reg r := by
  cases instruction with
  | core p =>
    cases p with
    | core c =>
      cases c with
      | core h =>
        cases h with
        | scalar op =>
          exact op.reg_unchanged s r (by simpa [keepsRegister] using keeps)
        | _ => contradiction
      | _ => contradiction
    | _ => contradiction
  | xorImmediate dst src value =>
    have apart : r ≠ dst := Ne.symm (by simpa [keepsRegister] using keeps)
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simp [Op.step, Crypto.RISCV64.reg_put, zero, apart]
  | branchNonnegative =>
    simp only [Op.step]
    split <;> rfl
  | _ => contradiction

private theorem decoded_keeps_register (s : CPU) (r : Reg) (code : List Op) (keeps : code.all (keepsRegister r) = true) :
    (runDecoded code s).reg r = s.reg r := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at keeps
    exact (ih (op.step s) keeps.2).trans (kept_register s r op keeps.1)

private theorem multiply_keeps_link (s : CPU) (count : Nat) : (runMultiplication s count).reg 1#5 = s.reg 1#5 := by
  induction count generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run_multiplication_succ, ih]
    exact (kept_register _ 1#5 multiplyBranch (by decide +kernel)).trans
      (decoded_keeps_register s 1#5 multiplyBody (by decide +kernel))

private theorem operation_keeps_link (s : CPU) (op : SboxOperation) : (runSboxOperation s op).reg 1#5 = s.reg 1#5 := by
  cases op with
  | square => exact decoded_keeps_register s 1#5 squareCode (by decide +kernel)
  | copyResult => exact decoded_keeps_register s 1#5 copySboxResultCode (by decide +kernel)
  | save slot =>
    exact decoded_keeps_register s 1#5 (saveSboxCode (slot != 0) slot) (by fin_cases slot <;> decide +kernel)
  | multiply slot =>
    exact (multiply_keeps_link (runDecoded (multiplyPrep slot) s) 8).trans
      (decoded_keeps_register s 1#5 (multiplyPrep slot) (by fin_cases slot <;> decide +kernel))

private theorem write_lanes_outside (m : Crypto.RISCV64.Memory) (base : BitVec 64) (data : Planes 64)
    (indices : List (Fin 8)) (p : BitVec 64) (outside : 64 ≤ (p - base).toNat) :
    (writeLanes m base data indices).cells p = m.cells p := by
  induction indices generalizing m with
  | nil => rfl
  | cons i tail ih =>
    have apart : 8 ≤ (p - (base + BitVec.ofNat 64 (8 * i.val))).toNat :=
      region_store_delta _ _ _ _ _ (by have := i.isLt; omega) outside
    exact (ih _).trans (write64_cells_outside _ _ _ _ apart)

def OutsideSboxWorkspace (s : CPU) (p : BitVec 64) : Prop :=
  ∀ slot : Fin 4, 64 ≤ (p - sboxSlotBase s slot).toNat

private theorem operation_preserves_cell (s : CPU) (op : SboxOperation) (p : BitVec 64)
    (outside : OutsideSboxWorkspace s p) : (runSboxOperation s op).mem.cells p = s.mem.cells p := by
  cases op with
  | square => rw [runSboxOperation, (square_effect s).2.2.1]
  | copyResult => rw [runSboxOperation, (copy_sbox_result_effect s).2.2.1]
  | save slot =>
    rw [runSboxOperation, (save_sbox_effect s (slot != 0) slot).1]
    exact write_lanes_outside _ _ _ _ p (outside slot)
  | multiply slot =>
    let ready := runDecoded (multiplyPrep slot) s
    obtain ⟨_, initial, count, _, contents, _, _, _⟩ := multiply_prep_effect s slot
    obtain ⟨_, _, mem, _, _, _, _⟩ := multiplication_effect ready count initial
    rw [runSboxOperation, mem, contents]

private theorem sbox_operations_preserve (s : CPU) (ops : List SboxOperation) :
    let out := ops.foldl runSboxOperation s
    out.reg 1#5 = s.reg 1#5 ∧
    ∀ p, OutsideSboxWorkspace s p → out.mem.cells p = s.mem.cells p := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons op rest ih =>
    let next := runSboxOperation s op
    obtain ⟨_, frame, _⟩ := sbox_operation_effect s op
    obtain ⟨link, keep⟩ := ih next
    refine ⟨link.trans (operation_keeps_link s op), ?_⟩
    intro p outside
    have nextOutside : OutsideSboxWorkspace next p := by
      intro slot
      rw [sboxSlotBase, frame.stack]
      exact outside slot
    exact (keep p nextOutside).trans (operation_preserves_cell s op p outside)

private theorem affine_preserves_links (s : CPU) (indices : List (Fin 8)) :
    let out := indices.foldl runAffineLane s
    out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  induction indices generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons i tail ih =>
    obtain ⟨link, stack⟩ := ih (runAffineLane s i)
    exact ⟨link.trans (decoded_keeps_register s 1#5 _ (by fin_cases i <;> decide +kernel)),
      stack.trans (decoded_keeps_register s 2#5 _ (by fin_cases i <;> decide +kernel))⟩

attribute [local irreducible] executeSboxCore runAffineLane runSboxOperation

theorem sbox_body_preserves (s : CPU) :
    let out := executeSboxBody s
    out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 ∧
    ∀ p, OutsideSboxWorkspace s p → 64 ≤ (p - s.reg 10#5).toNat → out.mem.cells p = s.mem.cells p := by
  let core := executeSboxCore s
  have ⟨link, kept⟩ := sbox_operations_preserve s sboxOperations
  obtain ⟨_, regs, _⟩ := sbox_core_effect s
  obtain ⟨afterLink, afterStack⟩ := affine_preserves_links core (List.finRange 8)
  have coreLink : (executeSboxCore s).reg 1#5 = s.reg 1#5 := by
    unfold executeSboxCore
    exact link
  refine ⟨afterLink.trans coreLink, afterStack.trans regs.stack, ?_⟩
  intro p outsideWrites outsideOutput
  obtain ⟨mem, _, _⟩ := affine_fold_effect core (List.finRange 8)
  unfold executeSboxBody
  rw [mem]
  have outside : 64 ≤ (p - core.reg 10#5).toNat := by rwa [regs.output]
  exact (write_lanes_outside _ _ _ _ p outside).trans (by unfold core executeSboxCore; exact kept p outsideWrites)

end Crypto.AES128CTR.RISCV64
