import Proofs.KzgDomain.Qualified.RISCVFirst

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.RISCV64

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


theorem Invocation.first_frame {base : Addr} {s : CPU} (c : Invocation base s) (p : Addr)
    (outside : ¬(scope base s).exclusive p) :
    (Crypto.X25519.Invert.RISCV64.execute rootFragment s).mem.cells p = s.mem.cells p := by
  have keep (ops : List Crypto.X25519.Invert.RISCV64.Op) (u : CPU)
      (rights : ∀ e ∈ Crypto.X25519.Invert.RISCV64.observations ops u, ∀ a ∈ e,
        Crypto.Baseline.CallAccess (scope base s) (memoryEvent a)) :
      (Crypto.X25519.Invert.RISCV64.execute ops u).mem.cells p = u.mem.cells p := by
    induction ops generalizing u with
    | nil => rfl
    | cons op tail ih =>
      have frame : (op.step u).mem.cells p = u.mem.cells p := by
        cases op with
        | shiftRight => rfl
        | core body => exact core_frame (scope base s) u body (rights _ List.mem_cons_self) p outside
      exact (ih (op.step u) (fun e seen => rights e (List.mem_cons_of_mem _ seen))).trans frame
  exact keep rootFragment s c.first_access



end Crypto.Kzg.Domain.Qualified.RISCV64
