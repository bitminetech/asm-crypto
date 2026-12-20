import Proofs.BlsFastAggregateVerifyCached.X86HeaderReplay
import Proofs.BlsFastAggregateVerifyCached.X86Select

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

theorem choose_checked (fast : Bool) : checkFragment fast 36 choose = true := by
  cases fast <;> decide +kernel

private theorem choose_plain (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, Crypto.BlsFpNeg.X86_64.localAccesses t i =
      Crypto.HMACSHA256.X86_64.localAccesses t i) : observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]


open Crypto.BlsXmd.X86_64 (record record_data)

open Crypto.BlsXmd.X86_64 (rd)
theorem choose_observations (s : Cpu) (live : s.ms = none) :
    observations choose s = record s.rip choose (chooseRows s) := by
  rw [← choose_events s live]
  apply choose_plain
  intro i member t
  simp only [choose,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def ChooseAccess (auth : Authority) (s : Cpu) :=
  ∀ a ∈ (chooseRows s).flatten, ∀ p, Crypto.X86_64.DataByte a p →
    canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

theorem choose_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 36#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) (access : ChooseAccess auth s)
    (target : canonical (s.rip+970#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip choose (chooseRows s))
      (chosen s) := by
  have check := choose_checked fast
  have data : DataGrants auth choose s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [choose_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done : execute choose s = chosen s := choose_effect s live target
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,choose_observations s live,done] at linked
  exact linked

#print axioms choose_checked
#print axioms choose_observations
#print axioms choose_linked

end Crypto.BlsFastAggregateVerifyCached.X86_64.Wrapper
