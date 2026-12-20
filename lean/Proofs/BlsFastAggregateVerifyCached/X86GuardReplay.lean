import Proofs.BlsFastAggregateVerifyCached.X86Guard
import Proofs.BlsFastAggregateVerifyCached.X86HeaderReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Wrapper

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

open Crypto.BlsG1Uncompress.X86_64 (DataGrants)

open Crypto.BlsSign.X86_64.Wrapper (grants_from_events)

theorem guard_checked (fast : Bool) : checkFragment fast 277 guardCode = true := by
  cases fast <;> decide +kernel

private theorem guard_plain (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, Crypto.BlsFpNeg.X86_64.localAccesses t i =
      Crypto.HMACSHA256.X86_64.localAccesses t i) : observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]


open Crypto.BlsXmd.X86_64 (record record_data)

open Crypto.BlsXmd.X86_64 (rd)
theorem guard_observations (s : Cpu) (live : s.ms = none) :
    observations guardCode s = record s.rip guardCode (guardRows s) := by
  rw [← guard_events s live]
  apply guard_plain
  intro i member t
  simp only [guardCode,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> rfl

def GuardAccess (auth : Authority) (s : Cpu) :=
  ∀ a ∈ (guardRows s).flatten, ∀ p, Crypto.X86_64.DataByte a p →
    canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

theorem guard_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 277#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) (access : GuardAccess auth s)
    (target : canonical (s.rip+729#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip guardCode (guardRows s))
      (guarded s) := by
  have check := guard_checked fast
  have data : DataGrants auth guardCode s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [guard_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done : execute guardCode s = guarded s := guard_effect s live target
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,guard_observations s live,done] at linked
  exact linked

#print axioms guard_checked
#print axioms guard_observations
#print axioms guard_linked

end Crypto.BlsFastAggregateVerifyCached.X86_64.Wrapper
