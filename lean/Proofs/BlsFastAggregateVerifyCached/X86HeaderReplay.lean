import Proofs.BlsFastAggregateVerifyCached.X86Prologue
import Proofs.BlsFastAggregateVerifyCached.X86Gate

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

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

theorem gate_checked (fast : Bool) : checkFragment fast 17 gate = true := by
  cases fast <;> decide +kernel

#print axioms gate_checked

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
def headerRows (s : Cpu) :=
  [[rd (s.regs.get .rcx+16#64)],[],[rd (s.regs.get .r9)],[]]

theorem hdr_observations (s : Cpu) (live : s.ms = none) :
    observations gate s = record s.rip gate (headerRows s) := by
  unfold headerRows
  rw [← gate_events s live]
  apply header_plain
  intro i member t
  simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> rfl

def HeaderAccess (auth : Authority) (s : Cpu) :=
  ∀ a ∈ (headerRows s).flatten, ∀ p, Crypto.X86_64.DataByte a p →
    canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

theorem header_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 17#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) (access : HeaderAccess auth s)
    (target : canonical (s.rip+1012#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip gate (headerRows s))
      (afterGate s) := by
  have check := gate_checked fast
  have data : DataGrants auth gate s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [hdr_observations s live] at member
    exact access a (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done : execute gate s = afterGate s := gate_effect s live target
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,hdr_observations s live,done] at linked
  exact linked

#print axioms hdr_observations
#print axioms header_linked

end Crypto.BlsFastAggregateVerifyCached.X86_64.Wrapper
