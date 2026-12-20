import Proofs.BlsFastAggregateVerifyCached.X86CompareEvents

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

private theorem compare_plain (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, Crypto.BlsFpNeg.X86_64.localAccesses t i =
      Crypto.HMACSHA256.X86_64.localAccesses t i) : observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]


open Crypto.BlsXmd.X86_64 (record record_data)


open Crypto.BlsXmd.X86_64 (Granted)

def comparisonRows (s : Cpu) := compareRows (s.regs.get .r15) (s.regs.get .r14)

theorem compare_observations (s : Cpu) (live : s.ms = none) :
    observations compareKey s = record s.rip compareKey (comparisonRows s) := by
  unfold comparisonRows
  rw [← compare_events s live]
  apply compare_plain
  intro i hit u
  simp only [compareKey,comparison,List.mem_append,compareStart,compareWord,compareEnd,
    List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with (((((((a|b)|c)|d)|e)|f)|g)|h)
  all_goals first
    | rcases a with rfl|rfl|rfl <;> rfl
    | rcases h with rfl|rfl <;> rfl
    | rcases b with rfl | rfl | rfl | rfl | rfl <;> rfl
    | rcases c with rfl | rfl | rfl | rfl | rfl <;> rfl
    | rcases d with rfl | rfl | rfl | rfl | rfl <;> rfl
    | rcases e with rfl | rfl | rfl | rfl | rfl <;> rfl
    | rcases f with rfl | rfl | rfl | rfl | rfl <;> rfl
    | rcases g with rfl | rfl | rfl | rfl | rfl <;> rfl


theorem compare_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip+131#64) = true) :
    execute compareKey s = checkedKey s := by
  have append : execute compareKey s = execute compareEnd (execute comparison s) := by
    simp only [compareKey,execute,List.foldl_append]
  have z := compare_all s live
  rw [append,compare_end _ z.live (by rw [z.rip,BitVec.add_assoc];exact target)]
  rfl

theorem compare_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 410#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth)
    (access : ∀ d ∈ (comparisonRows s).flatten, Granted auth d)
    (target : canonical (s.rip+131#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip compareKey (comparisonRows s))
      (checkedKey s) := by
  have check := compare_checked fast
  have data : DataGrants auth compareKey s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [compare_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done := compare_effect s live target
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data
    (by rw [done];exact (compare_all s live).live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,compare_observations s live,done] at linked
  exact linked

#print axioms compare_observations
#print axioms compare_effect
#print axioms compare_linked

end Crypto.BlsFastAggregateVerifyCached.X86_64.Wrapper
