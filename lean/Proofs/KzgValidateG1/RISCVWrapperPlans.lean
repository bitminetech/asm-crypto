import Proofs.KzgValidateG1.RISCVWrapper

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.Baseline (CallAccess)
open Crypto.BlsG1Uncompress.RISCV64 (read_region write_region)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)

private theorem saved_alignment {base : Addr} {s : CPU} (r : Resources base s) :
    (saved s).base.toNat % 8 = 0 := by
  rw [saved_base]
  change (s.reg 2#5 - 112#64).toNat % 8 = 0
  rw [BlsFpFromBytes.StandardRISCV64.stack_sub _ (by have := r.room; omega)]
  have := r.stackAlign
  omega

theorem spill_plan {base : Addr} {s : CPU} (r : Resources base s) (pc : s.pc = base) :
    Plan base (scopeAt base s) s (spillTrace base (savedBase s)) (runDecoded capture s) := by
  have loc : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  have rights {e : Event} (has : e ∈ spillTrace base (savedBase s)) :
      e.owned (scopeAt base s) ∧ e.allowed s.mem := by
    simp only [spillTrace, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at has
    rcases has with (rfl | savedHit) | rfl | rfl
    · exact r.ready.observed (by decide) (by decide +kernel) (fun _ h => False.elim (List.not_mem_nil h))
    · obtain ⟨i,inRange,rfl⟩ := List.mem_map.mp savedHit
      have small := List.mem_range.mp inRange
      apply r.ready.observed (by omega) (by change 2 + 2 * i + 2 ≤ 268; omega)
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      have incl p (hit : (saved s).Contains p) : (scopeAt base s).exclusive p := .inl (saved_inside r hit)
      have bound : 8 * i + 8 ≤ (saved s).bytes := by change 8 * i + 8 ≤ 104; omega
      have owns := owned_write (w := .double) (saved_valid r) incl bound
      have grant := write_region s.mem (saved s) (saved_valid r)
        (fun p h => r.writeStack p (saved_inside r h)) .double (8 * i) bound (saved_alignment r)
        (by change (8 * i) % 8 = 0; omega)
      rw [saved_base] at owns grant
      exact ⟨owns, grant⟩
    · exact r.ready.observed (by decide) (by decide +kernel) (fun _ h => False.elim (List.not_mem_nil h))
    · exact r.ready.observed (by decide) (by decide +kernel) (fun _ h => False.elim (List.not_mem_nil h))
  rw [← lift_run]
  have trace := spill_observes pc
  rw [← trace]
  refine block frame_sites.1 loc (by have := r.aligned; omega) (capture_straight s) ?_ ?_
  · intro e hit
    exact (rights (trace ▸ hit)).1
  · intro e hit
    exact (rights (trace ▸ hit)).2

theorem delegate_plan {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    (pc : t.pc = base + 228#64) :
    Plan base (scopeAt base s) t (callTrace base) (runDecoded delegate t) := by
  have rights {e : Event} (has : e ∈ callTrace base) : e.owned (scopeAt base s) ∧ e.allowed t.mem := by
    simp only [callTrace, List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl | rfl <;>
      exact ready.observed (by decide) (by decide +kernel) (fun _ h => False.elim (List.not_mem_nil h))
  rw [← lift_run]
  have trace := call_observes pc
  rw [← trace]
  refine block frame_sites.2.1 pc (by have := r.aligned; omega) (call_straight t) ?_ ?_
  · intro e hit
    exact (rights (trace ▸ hit)).1
  · intro e hit
    exact (rights (trace ▸ hit)).2

theorem restore_plan {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    {off : Nat} (branch : off = 198 ∨ off = 236)
    (pc : t.pc = base + BitVec.ofNat 64 off) (stk : t.reg 2#5 = savedBase s) :
    Plan base (scopeAt base s) t (restoreTrace base off (savedBase s)) (runDecoded restore t) := by
  have check : straightCheck off (lift restore) = true := by rcases branch with rfl | rfl; exact frame_sites.2.2.1; exact frame_sites.2.2.2
  have smallOff : off ≤ 236 := by rcases branch with rfl | rfl <;> decide
  have evenOff : off % 2 = 0 := by rcases branch with rfl | rfl <;> decide
  have rights {e : Event} (has : e ∈ restoreTrace base off (savedBase s)) :
      e.owned (scopeAt base s) ∧ e.allowed t.mem := by
    simp only [restoreTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with savedHit | rfl | rfl
    · obtain ⟨i,inRange,rfl⟩ := List.mem_map.mp savedHit
      have small := List.mem_range.mp inRange
      apply ready.observed (by omega) (by change off + 2 * i + 2 ≤ 268; omega)
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      have incl p (hit : (saved s).Contains p) : (scopeAt base s).protected p := by
        exact .inr (.inl (saved_inside r hit))
      have bound : 8 * i + 8 ≤ (saved s).bytes := by change 8 * i + 8 ≤ 104; omega
      have owns := owned_read (w := .double) (saved_valid r) incl bound
      have grant := read_region t.mem (saved s) (saved_valid r)
        (fun p h => ready.readStack p (saved_inside r h)) .double (8 * i) bound (saved_alignment r)
        (by change (8 * i) % 8 = 0; omega)
      rw [saved_base] at owns grant
      exact ⟨owns, grant⟩
    · exact ready.observed (by omega) (by change off + 26 + 2 ≤ 268; omega)
        (fun _ h => False.elim (List.not_mem_nil h))
    · exact ready.observed (by omega) (by change off + 28 + 2 ≤ 268; omega)
        (fun _ h => False.elim (List.not_mem_nil h))
  rw [← lift_run]
  have trace := restore_observes pc
  rw [stk] at trace
  rw [← trace]
  refine block check pc (by have := r.aligned; omega) (restore_straight t) ?_ ?_
  · intro e hit
    exact (rights (trace ▸ hit)).1
  · intro e hit
    exact (rights (trace ▸ hit)).2

end Crypto.KzgValidateG1.RISCV64
