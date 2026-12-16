import Proofs.KzgExtendedCells.RISCVPadRun
import Proofs.KzgDomain.Qualified.ARMBorrowing
import Proofs.KzgRootsOfUnity.Qualified.RISCVBorrow

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 950000

namespace Crypto.Kzg.ExtendedCells.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule reg_put memoryEvent)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Routine stackArea tableArea near_call_reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc enteredFrame_sp enteredFrame_reg ScopedPermissions)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.Kzg.Domain.Qualified.Borrowing (borrowedMemory borrowed_cells borrowed_permissions)
open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard)

def rootScope (base : Addr) (s : CPU) := Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scope (rootsBase base) (rootEntry base s) 8192

noncomputable def rootView (base : Addr) (s : CPU) : CPU :=
  Crypto.BlsFp6Mul.RISCV64.view (rootScope base s) (rootEntry base s)


private theorem frame_reg (base : Addr) (s : CPU) (r : Reg) :
    (rootEntry base s).reg r = ((rootsReady base (filled s)).put 1#5 (base + 76#64)).reg r := by
  unfold rootEntry rootsEntry CPU.reg
  rfl

section
variable {base : Addr} {s : CPU} (c : Invocation base s)
include c

theorem Invocation.root_entry_stack : (rootEntry base s).reg 2#5 = s.reg 2#5 - 112#64 := by
  rw [frame_reg]
  simp (config := {decide := true}) [rootsReady,reg_put,c.pad.stack]

theorem Invocation.root_entry_destination : (rootEntry base s).reg 11#5 = s.reg 12#5 := by
  rw [frame_reg]
  simp (config := {decide := true}) [rootsReady,reg_put,c.pad.copies.roots]
end

theorem root_entry_order (base : Addr) (s : CPU) : (rootEntry base s).reg 10#5 = inputAddress base riscvRootsOrderDelta := by
  rw [frame_reg]
  simp (config := {decide := true}) [rootsReady,reg_put]

theorem root_constants (base : Addr) (s : CPU) :
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants (rootsBase base) (rootEntry base s) =
      Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants (rootsBase base) (rootsReferenceCpu base s) := by
  simp (config := {decide := true}) only [Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants,
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.orderArea, root_entry_order, rootsReferenceCpu, reg_put, if_true, if_false]

theorem root_pool_listed {base : Addr} {s : CPU} {r : Crypto.Baseline.Region}
    (h : r ∈ Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants (rootsBase base) (rootEntry base s)) :
    r ∈ constants base s :=
  by
    simp only [constants,List.mem_append]
    exact .inl (.inl (.inr (root_constants base s ▸ h)))

theorem Invocation.root_edge {base : Addr} {s : CPU} (c : Invocation base s) :
    (rootEntry base s).pc = rootsBase base ∧ (rootEntry base s).reg 1#5 = base + BitVec.ofNat 64 (riscvRootsCall + 4) := by
  refine ⟨rfl,?_⟩
  rw [frame_reg]
  rw [reg_put];rfl

theorem Invocation.root_inside {base : Addr} {s : CPU} (c : Invocation base s) :
    ∀ p, (stackArea (rootEntry base s)).Contains p → (frame s).Contains p := by
  rw [roots_frame (c.root_entry_stack)]
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 480 ≤ 592; decide)

theorem Invocation.root_table {base : Addr} {s : CPU} (c : Invocation base s) : tableArea (rootEntry base s) 8192 = table s := by
  rw [tableArea, c.root_entry_destination]
  rfl

theorem Invocation.root_use {base : Addr} {s : CPU} (c : Invocation base s) :
    ∀ p, (rootScope base s).exclusive p → (scope base s).exclusive p := by
  rintro p (stack | dest)
  · exact .inl (c.root_inside p stack)
  · exact .inr (.inl (c.root_table ▸ dest))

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
    exact c.to_roots.1.keeps_permissions p

def narrow {P Q : Addr → Prop} (schedule : MemorySchedule P) (inside : ∀ p, Q p → P p) :
    MemorySchedule Q where
  advance := schedule.advance
  preserves tick s p held := schedule.preserves tick s p (inside p held)

end Crypto.Kzg.ExtendedCells.RISCV64
