import Proofs.KzgVerifyBlobKzgProof.X86Gate
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

open Crypto.BlsG1Uncompress.X86_64 (DataGrants)

open Crypto.BlsG1Uncompress.X86_64 (grants_from_events)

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
theorem first_checked (fast : Bool) : checkFragment fast 32 firstOps = true := by
  cases fast <;> decide +kernel

def firstRows (s : Cpu) :=
  [[],[],[],[rd (s.regs.get .r14)],[]]

theorem first_observations (s : Cpu) (live : s.ms = none) :
    observations firstOps s = record s.rip firstOps (firstRows s) := by
  change _ = firstLog s
  rw [← first_events s live]
  apply header_plain
  intro i member t
  simp only [firstOps,amount,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> rfl

def FirstAccess (auth : Authority) (s : Cpu) :=
  ∀ a ∈ (firstRows s).flatten, ∀ p, Crypto.X86_64.DataByte a p →
    canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

theorem first_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 32#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) (access : FirstAccess auth s)
    (target : canonical (s.rip+208#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip firstOps (firstRows s))
      (firstTest s) := by
  have check := first_checked fast
  have data : DataGrants auth firstOps s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [first_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done : execute firstOps s = firstTest s := first_effect s live target
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact (amount_effect s live).2.2.2)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,first_observations s live,done] at linked
  exact linked

#print axioms first_checked
#print axioms first_observations
#print axioms first_linked

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper
