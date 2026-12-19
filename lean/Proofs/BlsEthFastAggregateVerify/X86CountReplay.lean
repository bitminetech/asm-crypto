import Proofs.BlsEthFastAggregateVerify.X86HeaderReplay
import Proofs.BlsEthFastAggregateVerify.X86Count
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Wrapper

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

theorem count_checked (fast : Bool) : checkFragment fast 33 countOps = true := by
  cases fast <;> decide +kernel

#print axioms count_checked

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
def keyRows (s : Cpu) :=
  [[rd (s.regs.get .rdi+16#64)],[]]

theorem key_observations (s : Cpu) (live : s.ms = none) :
    observations countOps s = record s.rip countOps (keyRows s) := by
  change _ = countLog s
  rw [← count_events s live]
  apply header_plain
  intro i member t
  simp only [countOps,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;> rfl

def CountAccess (auth : Authority) (s : Cpu) :=
  ∀ a ∈ (keyRows s).flatten, ∀ p, Crypto.X86_64.DataByte a p →
    canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

theorem count_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 33#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) (access : CountAccess auth s)
    (target : canonical (s.rip+36#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip countOps (keyRows s))
      (inspected s) := by
  have check := count_checked fast
  have data : DataGrants auth countOps s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [key_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done : execute countOps s = inspected s := count_effect s live target
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,key_observations s live,done] at linked
  exact linked

#print axioms key_observations
#print axioms count_linked

end Crypto.BlsEthFastAggregateVerify.X86_64.Wrapper
