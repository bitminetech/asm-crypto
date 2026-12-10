import Proofs.BlsFpSqrt.ARMStandardRestricted
import Proofs.BlsFpPow.RISCVStandardLinked

namespace Crypto.BlsFpSqrt.RISCV64.ViewOps

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Memory Width Access memoryEvent)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFpSqrt.ARM64.Restricted
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)

@[simp] private theorem restrict_write8_eq (scope : BorrowScope) (m : Memory) (p : Addr) (v : BitVec 8) :
    restrictMem scope (m.write8 p v) = (restrictMem scope m).write8 p v :=
  restrict_write8 scope m p v

@[simp] theorem view_regs (scope : BorrowScope) (s : CPU) : (view scope s).regs = s.regs := rfl
@[simp] theorem view_pc (scope : BorrowScope) (s : CPU) : (view scope s).pc = s.pc := rfl
@[simp] theorem view_mem (scope : BorrowScope) (s : CPU) : (view scope s).mem = restrictMem scope s.mem := rfl
@[simp] theorem view_register (scope : BorrowScope) (s : CPU) (r : Crypto.RISCV64.Reg) :
    (view scope s).reg r = s.reg r := rfl

private theorem scalar_view (scope : BorrowScope) (op : Crypto.RISCV64.Instruction) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  rcases op with ⟨op, width⟩
  cases op
  case load w d base off =>
    cases w <;> simp [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, view,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write,
      Crypto.RISCV64.CPU.reg]
  case store w r base off =>
    cases w <;> simp [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, view,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg]
  case branch b x y off =>
    simp only [Crypto.RISCV64.Instruction.step, view_register]
    split <;> rfl
  all_goals rfl

theorem step_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | scalar i => exact scalar_view scope i s
        | _ => rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord =>
    simp [Op.step, view, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
      Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg]
  | setIfZero | xorImmediate => rfl
  | branchNonnegative =>
    simp only [Op.step, view_register]
    split <;> rfl

theorem accesses_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.accesses (view scope s) = op.accesses s :=
  op.accesses_agree (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩

private theorem width_store_outside (m : Memory) (addr p v : Addr) (w : Width)
    (outside : w.bytes ≤ (p - addr).toNat) : (w.store m addr v).cells p = m.cells p := by
  cases w with
  | byte =>
    apply Crypto.ARM64.Imported.cells_write8_outside
    intro same
    subst p
    simp [Width.bytes] at outside
  | word => exact Crypto.ARM64.Imported.write32_cells_outside _ _ _ _ outside
  | double => exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ outside

private theorem scalar_frame (scope : BorrowScope) (s : CPU) (i : Crypto.RISCV64.Instruction)
    (rights : ∀ a ∈ i.observations s, Crypto.Baseline.CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (i.step s).mem.cells p = s.mem.cells p := by
  rcases i with ⟨op, width⟩
  cases op <;> simp only [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.memory_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_write]
  case store w src base off =>
    let addr := s.reg base + off
    have allowed := rights (.write addr w) (by simp [Crypto.RISCV64.Instruction.observations,
      Crypto.RISCV64.Op.accesses, addr])
    apply width_store_outside
    by_contra! hit
    exact outside (allowed.2.1 _ ⟨(p - addr).toNat, hit,
      (Crypto.ARM64.Imported.address_reconstruct addr p).symm⟩)
  case branch => split <;> rfl

theorem op_frame (scope : BorrowScope) (s : CPU) (op : Op)
    (rights : ∀ a ∈ op.accesses s, Crypto.Baseline.CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | scalar i => exact scalar_frame scope s i rights p outside
        | _ => rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord | setIfZero | xorImmediate => rfl
  | branchNonnegative => simp only [Op.step]; split <;> rfl

end Crypto.BlsFpSqrt.RISCV64.ViewOps
