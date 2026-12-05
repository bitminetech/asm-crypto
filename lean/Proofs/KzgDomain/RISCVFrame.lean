import Proofs.KzgDomain.RISCVRootsInvoke

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Memory Width Access memoryEvent)
open Crypto.AES128CTR.RISCV64 (Op)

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

theorem core_frame (scope : BorrowScope) (s : CPU) (op : Op)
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


end Crypto.Kzg.Domain.RISCV64
