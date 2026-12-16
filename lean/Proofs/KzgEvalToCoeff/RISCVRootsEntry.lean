import Proofs.KzgEvalToCoeff.RISCVSail
import Proofs.KzgDomain.Qualified.ARMBorrowing
import Proofs.KzgRootsOfUnity.Qualified.RISCVBorrow

set_option autoImplicit false

namespace Crypto.Kzg.EvalToCoeff.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule reg_put memoryEvent)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Routine stackArea tableArea near_call_reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc enteredFrame_sp enteredFrame_reg ScopedPermissions)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.Kzg.Domain.Qualified.Borrowing (borrowedMemory borrowed_cells borrowed_permissions)
open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard)

def rootEntry (base : Addr) (s : CPU) := rootsCall.step (rootsReady base s)

def rootScope (base : Addr) (s : CPU) := Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scope (rootsBase base) (rootEntry base s) 4096

noncomputable def rootView (base : Addr) (s : CPU) : CPU :=
  Crypto.BlsFp6Mul.RISCV64.view (rootScope base s) (rootEntry base s)

theorem ready_stack (base : Addr) (s : CPU) : (rootsReady base s).reg 2#5 = s.reg 2#5 - 112#64 := by
  change ((((((framed 0 s).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)).put
    10#5 (s.reg 11#5)).put 11#5 (s.reg 11#5)).put 10#5
    (inputAddress base riscvRootsOrderDelta)).reg 2#5 = _
  simp (config := {decide := true}) only [reg_put, if_true, if_false]
  rw [(entered_frame_matches s).1]
  exact enteredFrame_sp .key s

theorem ready_pc (base : Addr) (s : CPU) : (rootsReady base s).pc = s.pc + 44#64 := by
  change (framed 0 s).pc + 16#64 = _
  rw [(entered_frame_matches s).1, enteredFrame_pc, BitVec.add_assoc]
  rfl

theorem root_entry_stack (base : Addr) (s : CPU) : (rootEntry base s).reg 2#5 = s.reg 2#5 - 112#64 := by
  rw [rootEntry, rootsCall, near_call_reg, reg_put, if_neg (by decide : (2#5 : Reg) ≠ 1#5), ready_stack]
  rfl

theorem root_entry_destination (base : Addr) (s : CPU) : (rootEntry base s).reg 11#5 = s.reg 11#5 := by
  rw [rootEntry, rootsCall, near_call_reg, reg_put, if_neg (by decide : (11#5 : Reg) ≠ 1#5)]
  change ((((((framed 0 s).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)).put
    10#5 (s.reg 11#5)).put 11#5 (s.reg 11#5)).put 10#5
    (inputAddress base riscvRootsOrderDelta)).reg 11#5 = _
  simp (config := {decide := true}) only [reg_put, if_true, if_false]

theorem root_entry_order (base : Addr) (s : CPU) : (rootEntry base s).reg 10#5 = inputAddress base riscvRootsOrderDelta := by
  rw [rootEntry, rootsCall, near_call_reg, reg_put, if_neg (by decide : (10#5 : Reg) ≠ 1#5)]
  change ((((((framed 0 s).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)).put
    10#5 (s.reg 11#5)).put 11#5 (s.reg 11#5)).put 10#5
    (inputAddress base riscvRootsOrderDelta)).reg 10#5 = _
  simp (config := {decide := true}) only [reg_put, if_true, if_false]

theorem root_constants (base : Addr) (s : CPU) :
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants (rootsBase base) (rootEntry base s) =
      Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants (rootsBase base) (rootsReferenceCpu base s) := by
  simp (config := {decide := true}) only [Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants,
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.orderArea, root_entry_order, rootsReferenceCpu, reg_put, if_true, if_false]

theorem root_pool_listed {base : Addr} {s : CPU} {r : Crypto.Baseline.Region}
    (h : r ∈ Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants (rootsBase base) (rootEntry base s)) :
    r ∈ constants base s :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (root_constants base s ▸ h)))

theorem Invocation.root_edge {base : Addr} {s : CPU} (c : Invocation base s) :
    (rootEntry base s).pc = rootsBase base ∧ (rootEntry base s).reg 1#5 = base + BitVec.ofNat 64 (riscvRootsCall + 4) := by
  have site : (rootsReady base s).pc = base + BitVec.ofNat 64 riscvRootsCall := by
    rw [ready_pc, c.pc]
    rfl
  exact ⟨(roots_edge site).1, (roots_edge site).2.1⟩

theorem Invocation.root_inside {base : Addr} {s : CPU} (c : Invocation base s) :
    ∀ p, (stackArea (rootEntry base s)).Contains p → (frame s).Contains p := by
  rw [roots_frame (root_entry_stack base s)]
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 480 ≤ 592; decide)

theorem root_table (base : Addr) (s : CPU) : tableArea (rootEntry base s) 4096 = table s := by
  rw [tableArea, root_entry_destination]
  rfl

theorem Invocation.root_use {base : Addr} {s : CPU} (c : Invocation base s) :
    ∀ p, (rootScope base s).exclusive p → (scope base s).exclusive p := by
  rintro p (stack | dest)
  · exact .inl (c.root_inside p stack)
  · exact .inr (.inl (root_table base s ▸ dest))

theorem Invocation.root_share {base : Addr} {s : CPU} (_ : Invocation base s) :
    ∀ p, (rootScope base s).shared p → (scope base s).shared p :=
  by
    rintro p (code | ⟨r, listed, inside⟩)
    · exact .inr (.inr (.inl code))
    · exact .inr (.inr (.inr ⟨r, root_pool_listed listed, inside⟩))

theorem Invocation.root_protected {base : Addr} {s : CPU} (c : Invocation base s) :
    ∀ p, (rootScope base s).protected p → (scope base s).protected p :=
  fun p h => h.elim (fun hit => .inl (c.root_share p hit)) (fun hit => .inr (c.root_use p hit))

theorem Invocation.root_permissions {base : Addr} {s : CPU} (c : Invocation base s) (p : Addr) :
    (rootEntry base s).mem.perm p = s.mem.perm p :=
  by
    rw [show rootEntry base s = Crypto.X25519.Invert.RISCV64.execute rootFragment s from (roots_fragment_exec base s c.pc).symm]
    have unchanged (ops : List Crypto.X25519.Invert.RISCV64.Op) (before : CPU) :
        (Crypto.X25519.Invert.RISCV64.execute ops before).mem.perm p = before.mem.perm p := by
      induction ops generalizing before with
      | nil => rfl
      | cons op tail ih => exact (ih (op.step before)).trans (op.permissions before p)
    exact unchanged rootFragment s

def narrow {P Q : Addr → Prop} (schedule : MemorySchedule P) (inside : ∀ p, Q p → P p) :
    MemorySchedule Q where
  advance := schedule.advance
  preserves tick s p held := schedule.preserves tick s p (inside p held)

end Crypto.Kzg.EvalToCoeff.RISCV64
