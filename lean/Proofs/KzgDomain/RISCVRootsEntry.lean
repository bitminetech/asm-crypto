import Proofs.KzgDomain.RISCVSail
import Proofs.KzgDomain.ARMBorrowing

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule reg_put memoryEvent)
open Crypto.Kzg.RootsOfUnity.RISCV64 (Routine stackArea tableArea near_call_reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc enteredFrame_sp enteredFrame_reg ScopedPermissions)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.Kzg.Domain.ARM64 (borrowedMemory borrowed_cells borrowed_permissions)
open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard)

def rootEntry (s : CPU) := rootsCall.step (rootsReady s)

def rootScope (base : Addr) (s : CPU) := Crypto.Kzg.RootsOfUnity.RISCV64.scope (rootsBase base) (rootEntry s) 4096

noncomputable def rootView (base : Addr) (s : CPU) :=
  (rootEntry s).write (borrowedMemory (rootScope base s) (rootEntry s).mem)

theorem ready_stack (s : CPU) : (rootsReady s).reg 2#5 = s.reg 2#5 - 112#64 := by
  change (((framed 0 s).put 9#5 (s.reg 10#5)).put 11#5 4096#64).reg 2#5 = _
  rw [reg_put, if_neg (by decide : (2#5 : Reg) ≠ 11#5), reg_put, if_neg (by decide : (2#5 : Reg) ≠ 9#5)]
  rw [(entered_frame_matches s).1]
  exact enteredFrame_sp .key s

theorem ready_pc (s : CPU) : (rootsReady s).pc = s.pc + 32#64 := by
  change (framed 0 s).pc + 4#64 = _
  rw [(entered_frame_matches s).1, enteredFrame_pc, BitVec.add_assoc]
  rfl

theorem root_entry_stack (s : CPU) : (rootEntry s).reg 2#5 = s.reg 2#5 - 112#64 := by
  rw [rootEntry, rootsCall, near_call_reg, reg_put, if_neg (by decide : (2#5 : Reg) ≠ 1#5), ready_stack]
  rfl

theorem root_entry_destination (s : CPU) : (rootEntry s).reg 10#5 = s.reg 10#5 := by
  rw [rootEntry, rootsCall, near_call_reg, reg_put, if_neg (by decide : (10#5 : Reg) ≠ 1#5)]
  change (((framed 0 s).put 9#5 (s.reg 10#5)).put 11#5 4096#64).reg 10#5 = _
  rw [reg_put, if_neg (by decide : (10#5 : Reg) ≠ 11#5), reg_put, if_neg (by decide : (10#5 : Reg) ≠ 9#5),
    (entered_frame_matches s).1]
  exact enteredFrame_reg .key s _ (by decide)

theorem root_entry_size (s : CPU) : (rootEntry s).reg 11#5 = 4096#64 := by
  rw [rootEntry, rootsCall, near_call_reg, reg_put, if_neg (by decide : (11#5 : Reg) ≠ 1#5)]
  change (((framed 0 s).put 9#5 (s.reg 10#5)).put 11#5 4096#64).reg 11#5 = _
  rw [reg_put, if_pos rfl]
  rfl

theorem Invocation.root_edge {base : Addr} {s : CPU} (c : Invocation base s) :
    (rootEntry s).pc = rootsBase base ∧ (rootEntry s).reg 1#5 = base + BitVec.ofNat 64 (riscvRootsCall + 4) := by
  have site : (rootsReady s).pc = base + BitVec.ofNat 64 riscvRootsCall := by
    rw [ready_pc, c.pc]
    rfl
  exact ⟨(roots_edge site).1, (roots_edge site).2.1⟩

theorem Invocation.root_inside {base : Addr} {s : CPU} (c : Invocation base s) :
    ∀ p, (stackArea (rootEntry s)).Contains p → (frame s).Contains p := by
  rw [roots_frame (root_entry_stack s)]
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 432 ≤ 544; decide)

theorem root_table (s : CPU) : tableArea (rootEntry s) 4096 = table s := by
  rw [tableArea, root_entry_destination]
  rfl

theorem Invocation.root_use {base : Addr} {s : CPU} (c : Invocation base s) :
    ∀ p, (rootScope base s).exclusive p → (scope base s).exclusive p := by
  rintro p (stack | dest)
  · exact .inl (c.root_inside p stack)
  · exact .inr (root_table s ▸ dest)

theorem Invocation.root_share {base : Addr} {s : CPU} (_ : Invocation base s) :
    ∀ p, (rootScope base s).shared p → (scope base s).shared p :=
  fun _ hit => .inr (.inr hit)

theorem Invocation.root_protected {base : Addr} {s : CPU} (c : Invocation base s) :
    ∀ p, (rootScope base s).protected p → (scope base s).protected p :=
  fun p h => h.elim (fun hit => .inl (c.root_share p hit)) (fun hit => .inr (c.root_use p hit))

theorem Invocation.fixed_readonly {base : Addr} {s : CPU} (c : Invocation base s) {p : Addr}
    (shared : fixedRegion base p) : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
  cases writes : ((s.mem.perm p).w && !(s.mem.perm p).x)
  · rfl
  · rcases c.permissions.write p writes with stack | output
    · exact (c.stackFixed p stack shared).elim
    · exact (c.tableFixed p output shared).elim

theorem Invocation.root_permissions {base : Addr} {s : CPU} (c : Invocation base s) (p : Addr) :
    (rootEntry s).mem.perm p = s.mem.perm p :=
  by
    rw [show rootEntry s = Crypto.X25519.Invert.RISCV64.execute rootFragment s from (roots_fragment_exec s).symm]
    have unchanged (ops : List Crypto.X25519.Invert.RISCV64.Op) (before : CPU) :
        (Crypto.X25519.Invert.RISCV64.execute ops before).mem.perm p = before.mem.perm p := by
      induction ops generalizing before with
      | nil => rfl
      | cons op tail ih => exact (ih (op.step before)).trans (op.permissions before p)
    exact unchanged rootFragment s

theorem Invocation.root_view_agrees {base : Addr} {s : CPU} (c : Invocation base s) :
    BorrowAgreement (rootScope base s).protected (rootView base s) (rootEntry s) := by
  refine ⟨rfl, rfl, borrowed_cells _ (fun p h outside => ?_)⟩
  rcases h with shared | exclusive
  · rw [c.root_permissions p]
    exact c.fixed_readonly (c.root_share p shared)
  · exact (outside exclusive).elim

theorem Invocation.root_view_permissions {base : Addr} {s : CPU} (_ : Invocation base s) :
    ScopedPermissions (rootScope base s) (rootView base s).mem := by
  have grants := borrowed_permissions (rootScope base s) (rootEntry s).mem
  exact ⟨grants.read, grants.execute, grants.write⟩

def narrow {P Q : Addr → Prop} (schedule : MemorySchedule P) (inside : ∀ p, Q p → P p) :
    MemorySchedule Q where
  advance := schedule.advance
  preserves tick s p held := schedule.preserves tick s p (inside p held)

end Crypto.Kzg.Domain.RISCV64
