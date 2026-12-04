import Models.RISCV64SailRetirement
import Models.RISCV64SailRun

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

private theorem success_commit {r : ExecutionResult} {t out : Machine}
    (h : ((match r with
      | .Retire_Success () => do tick_pc (); pure true
      | _ => pure false : SailM Bool)).run t = .ok true out) :
    r = .Retire_Success () ∧ (tick_pc ()).run t = .ok () out := by
  cases r <;> simp only [run_bind, run_map,run_pure] at h <;> try (cases h)
  next u => cases u; cases e : (tick_pc ()).run t <;> simp_all

/-- Successful scalar retirement factors into an actual instruction dispatch
and the separate PC commit used by the upstream active hart. -/
theorem retire_dispatch {m out : Machine} {s : CPU} {n : Nat} {i : instruction}
    (regs : RegistersAgree m s) (ran : (retireScalar n i).run m = .ok true out) :
    ∃ t, Executes (setNextPC m (s.advance n).pc) i t ∧ (tick_pc ()).run t = .ok () out := by
  simp only [retireScalar,run_bind, run_map,run_get_arch_pc m s regs,run_set_next_pc,← pc_advance] at ran
  cases e : (executeSupported i).run (setNextPC m (s.advance n).pc) with
  | error err t => rw [e] at ran; cases ran
  | ok result t =>
    rw [e] at ran
    cases result with
    | ExecuteAs j =>
      cases e' : (executeSupported j).run t with
      | error err u => simp [e'] at ran
      | ok r u =>
        simp only [run_bind, run_map,e'] at ran
        obtain ⟨rfl,commit⟩ := success_commit (r := r) (t := u) ran
        exact ⟨u,.expanded j t e e',commit⟩
    | Retire_Success v =>
      cases v
      obtain ⟨_,commit⟩ := success_commit (r := .Retire_Success ()) ran
      exact ⟨t,.direct e,commit⟩
    | _ => simp at ran

/-- A fetched, decoded and retired scalar instruction has the same execution
and PC commit as the pinned active-hart body on an uninterrupted hart. -/
theorem active_of_retirement {m out : Machine} {s : CPU} {bits : FetchResult} {n : Nat} {ast : instruction}
    (tick : Nat) (hart : ActiveHart m) (regs : RegistersAgree m s)
    (fetching : (fetch ()).run m = .ok bits m)
    (decode : decodeFetched m bits = some (n,.ok ast m))
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (ran : (retireScalar n ast).run m = .ok true out) :
    ∃ word t, (activeScalar tick).run m = .ok (.Step_Execute (.Retire_Success (),word)) t ∧
      (tick_pc ()).run t = .ok () out := by
  obtain ⟨t,e,pc⟩ := retire_dispatch regs ran
  cases bits with
  | F_Base w =>
    obtain ⟨rfl,d⟩ := (Option.some.inj decode |> Prod.mk.inj)
    exact ⟨w,t,active_base m t _ tick w ast hart regs.pc fetching d e,pc⟩
  | F_RVC w =>
    obtain ⟨rfl,d⟩ := (Option.some.inj decode |> Prod.mk.inj)
    exact ⟨_,t,active_compressed m t _ tick w ast hart regs.pc fetching enabled d e,pc⟩
  | F_Error | F_Ext_Error => cases decode

end Crypto.RISCV64.SailPort
