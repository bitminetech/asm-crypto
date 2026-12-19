import Proofs.KzgTrustedSetupOfBytes.X86Prologue
import Proofs.KzgTrustedSetupOfBytes.X86Gate
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper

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

private theorem header_plain (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, Crypto.BlsFpNeg.X86_64.localAccesses t i =
      Crypto.HMACSHA256.X86_64.localAccesses t i) : observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]

open Crypto.BlsXmd.X86_64 (record record_data)

open Crypto.BlsXmd.X86_64 (rd)
theorem first_checked (fast : Bool) : checkFragment fast 26 firstOps = true := by
  cases fast <;> decide +kernel

def firstRows (s : Cpu) :=
  [[rd (s.regs.get .rbx+16#64)],[]]

theorem first_observations (s : Cpu) (live : s.ms = none) :
    observations firstOps s = record s.rip firstOps (firstRows s) := by
  change _ = firstLog s
  rw [← first_events s live]
  apply header_plain
  intro i member t
  simp only [firstOps,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;> rfl

def FirstAccess (auth : Authority) (s : Cpu) :=
  ∀ a ∈ (firstRows s).flatten, ∀ p, Crypto.X86_64.DataByte a p →
    canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

theorem first_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 26#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) (access : FirstAccess auth s)
    (target : canonical (s.rip+255#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip firstOps (firstRows s))
      (firstTest s) := by
  have check := first_checked fast
  have data : DataGrants auth firstOps s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [first_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done : execute firstOps s = firstTest s := first_effect s live target
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,first_observations s live,done] at linked
  exact linked

theorem middle_checked (fast : Bool) : checkFragment fast 40 middleOps = true := by
  cases fast <;> decide +kernel

def middleRows (s : Cpu) :=
  [[rd (s.regs.get .rbp+16#64)],[]]

theorem middle_observations (s : Cpu) (live : s.ms = none) :
    observations middleOps s = record s.rip middleOps (middleRows s) := by
  change _ = middleLog s
  rw [← middle_events s live]
  apply header_plain
  intro i member t
  simp only [middleOps,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;> rfl

def MiddleAccess (auth : Authority) (s : Cpu) :=
  ∀ a ∈ (middleRows s).flatten, ∀ p, Crypto.X86_64.DataByte a p →
    canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

theorem middle_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 40#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) (access : MiddleAccess auth s)
    (target : canonical (s.rip+241#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip middleOps (middleRows s))
      (middleTest s) := by
  have check := middle_checked fast
  have data : DataGrants auth middleOps s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [middle_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done : execute middleOps s = middleTest s := middle_effect s live target
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,middle_observations s live,done] at linked
  exact linked

theorem last_checked (fast : Bool) : checkFragment fast 54 lastOps = true := by
  cases fast <;> decide +kernel

def lastRows (s : Cpu) :=
  [[rd (s.regs.get .r12+16#64)],[]]

theorem last_observations (s : Cpu) (live : s.ms = none) :
    observations lastOps s = record s.rip lastOps (lastRows s) := by
  change _ = lastLog s
  rw [← last_events s live]
  apply header_plain
  intro i member t
  simp only [lastOps,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;> rfl

def LastAccess (auth : Authority) (s : Cpu) :=
  ∀ a ∈ (lastRows s).flatten, ∀ p, Crypto.X86_64.DataByte a p →
    canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

theorem last_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 54#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) (access : LastAccess auth s)
    (target : canonical (s.rip+227#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip lastOps (lastRows s))
      (lastTest s) := by
  have check := last_checked fast
  have data : DataGrants auth lastOps s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [last_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done : execute lastOps s = lastTest s := last_effect s live target
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,last_observations s live,done] at linked
  exact linked

#print axioms first_checked
#print axioms first_observations
#print axioms first_linked
#print axioms middle_checked
#print axioms middle_observations
#print axioms middle_linked
#print axioms last_checked
#print axioms last_observations
#print axioms last_linked

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper
