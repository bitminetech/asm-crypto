import Proofs.BlsFastAggregateVerifyCached.X86InitWalk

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

private theorem cursor_plain (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, Crypto.BlsFpNeg.X86_64.localAccesses t i =
      Crypto.HMACSHA256.X86_64.localAccesses t i) : observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]


open Crypto.BlsXmd.X86_64 (record record_data)

open Crypto.BlsXmd.X86_64 (rd)
theorem cursor_observations (s : Cpu) (live : s.ms = none) :
    observations cursorCode s = record s.rip cursorCode (cursorRows s) := by
  rw [← cursor_events s live]
  apply cursor_plain
  intro i member t
  simp only [cursorCode,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> rfl

def CursorAccess (auth : Authority) (s : Cpu) :=
  ∀ a ∈ (cursorRows s).flatten, ∀ p, Crypto.X86_64.DataByte a p →
    canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

theorem cursor_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 98#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) (access : CursorAccess auth s) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip cursorCode (cursorRows s))
      (advanced s) := by
  have check := cursor_checked fast
  have data : DataGrants auth cursorCode s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [cursor_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done : execute cursorCode s = advanced s := advance_effect s live
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,cursor_observations s live,done] at linked
  exact linked

#print axioms cursor_observations
#print axioms cursor_linked

end Crypto.BlsFastAggregateVerifyCached.X86_64.Wrapper
