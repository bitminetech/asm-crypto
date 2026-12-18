import Proofs.BlsMiller.RISCVResources
import Proofs.ModularAdd.RISCVAccess

set_option autoImplicit false
set_option maxRecDepth 18000
namespace Crypto.BlsMiller.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Reg)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)

def localFrame (l : Layout) (own : Nat) : Region := ⟨l.work,own⟩

variable {k : Bool} {l : Layout} {own : Nat} {start s : CPU}

theorem local_slice (space : Space l own) :
    localFrame l own = slice (l.stack own) l.spill.bytes own := by
  unfold localFrame
  rw [space.start]
  rfl

theorem Context.local_windows (c : Context k start l own s) (pos : 0 < own) :
    ReadWindow (localFrame l own) s.mem ∧ WriteWindow (localFrame l own) s.mem := by
  have valid : (localFrame l own).Valid := by
    rw [local_slice c.bounds.space]
    exact slice_valid _ _ _ c.bounds.space.stack (Nat.le_refl _) pos
  have inside (p) : (localFrame l own).Contains p → (l.stack own).Contains p := by
    rw [local_slice c.bounds.space]
    exact slice_inside _ _ _ c.bounds.space.stack (Nat.le_refl _) pos p
  have aligned : (localFrame l own).base.toNat % 8 = 0 := by
    change l.work.toNat % 8 = 0
    have h := c.bounds.aligned.work
    omega
  exact ⟨read_window valid aligned (fun p hit => c.memory.reads p (.inr (.inr (inside p hit)))),
    write_window valid aligned (fun p hit => c.memory.writes p (.inr (.inr (inside p hit))))⟩

theorem Context.reload (c : Context k start l own s) (pos : 0 < own) (sp : s.reg 2 = l.work) :
    SizedWindows own [2#5] [] s := by
  refine ⟨?_,by simp⟩
  intro r mem
  have h : r = 2 := List.mem_singleton.mp mem
  rw [h,sp]
  exact (c.local_windows pos).1

theorem Context.allocate (c : Context k start l own s) (pos : 0 < own)
    {t : CPU} (sp : t.reg 2 = l.work) (same : t.mem = s.mem) : SizedWindows own [] [2#5] t := by
  refine ⟨by simp,?_⟩
  intro r mem
  have h : r = 2 := List.mem_singleton.mp mem
  rw [h,sp,same]
  exact (c.local_windows pos).2

#print axioms local_slice
#print axioms Context.local_windows
#print axioms Context.reload
#print axioms Context.allocate

end Crypto.BlsMiller.RISCV64
