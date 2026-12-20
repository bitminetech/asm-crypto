import Proofs.BlsFastAggregateVerifyCached.X86Ahead
import Proofs.BlsFastAggregateVerifyCached.X86GuardReplay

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


open Crypto.BlsXmd.X86_64 (rd)

def leftRows (s : Cpu) := [[rd (s.regs.get .rsp+312#64)],[]]
private theorem left_plain (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, Crypto.BlsFpNeg.X86_64.localAccesses t i =
      Crypto.HMACSHA256.X86_64.localAccesses t i) : observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]


open Crypto.BlsXmd.X86_64 (record record_data)

theorem left_observations (s : Cpu) (live : s.ms = none) :
    observations checkLeft s = record s.rip checkLeft (leftRows s) := by
  unfold leftRows
  rw [← left_events s live]
  apply left_plain
  intro i member t
  simp only [checkLeft,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;> rfl

def LeftAccess (auth : Authority) (s : Cpu) :=
  ∀ a ∈ (leftRows s).flatten, ∀ p, Crypto.X86_64.DataByte a p →
    canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

theorem left_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 296#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) (access : LeftAccess auth s)
    (target : canonical (s.rip+77#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip checkLeft (leftRows s))
      (tested s) := by
  have check := left_checked fast
  have data : DataGrants auth checkLeft s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [left_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done : execute checkLeft s = tested s := left_effect s live target
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,left_observations s live,done] at linked
  exact linked


def nextRows (s : Cpu) := [[rd (s.regs.get .rbp)],[rd (s.regs.get .r12+24#64)],[]]
theorem next_observations (s : Cpu) (live : s.ms = none) :
    observations checkNext s = record s.rip checkNext (nextRows s) := by
  unfold nextRows
  rw [← next_events s live]
  apply left_plain
  intro i member t
  simp only [checkNext,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> rfl

def NextAccess (auth : Authority) (s : Cpu) :=
  ∀ a ∈ (nextRows s).flatten, ∀ p, Crypto.X86_64.DataByte a p →
    canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

theorem next_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 307#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) (access : NextAccess auth s)
    (target : canonical (s.rip+66#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip checkNext (nextRows s))
      (peeked s) := by
  have check := next_checked fast
  have data : DataGrants auth checkNext s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [next_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done : execute checkNext s = peeked s := next_effect s live target
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,next_observations s live,done] at linked
  exact linked

#print axioms left_observations
#print axioms left_linked
#print axioms next_observations
#print axioms next_linked

end Crypto.BlsFastAggregateVerifyCached.X86_64.Wrapper
