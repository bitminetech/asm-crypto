import Proofs.KzgVerifyBlobKzgProof.X86CalcOps
import Proofs.KzgVerifyBlobKzgProof.X86CalcSteps

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper.Follow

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


open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.BlsXmd.X86_64 (record record_data)


open Crypto.BlsAggregate.X86_64 (parse_test parseTested)


open Crypto.Poly1305.X86_64 (leaWord lea_word_effect step_add_operand)


def calcLog (c : Calculation) (s : Cpu) := record s.rip (calcOps c)
  [[],[],[],[],[⟨true,s.regs.get .r14 + 138240#64,8⟩]]

theorem calc_events (c : Calculation) (s : Cpu) (live : s.ms = none) :
    observations (calcOps c) s = calcLog c s := by
  cases c <;> simp (disch := exact live) only [calcOps,observations,calcLog,record,
    lea_word_effect,move_q]
  all_goals simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,dataAccesses,
    leaWord,operandAccess,Ea.addr,Ea.offset,Regs.get_set_ne]

theorem calc_active (c : Calculation) (s : Cpu) (live : s.ms = none) : (arranged c s).ms = none := by
  cases c <;> simp [arranged,live]

theorem calc_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu} (c : Calculation)
    (pc : s.rip = base + BitVec.ofNat 64 (argPC c)) (live : s.ms = none)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth)
    (write : ∀ p, Crypto.X86_64.DataByte ⟨true,s.regs.get .r14 + 138240#64,8⟩ p →
      canonical p = true ∧ auth.writable p) :
    LinkedReplay (profileWrapperFamily fast base) auth s (calcLog c s) (arranged c s) := by
  have check := calc_checked fast c
  have data : DataGrants auth (calcOps c) s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [calc_events c s live,calcLog] at member
    have j := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
    simp at j
    subst a
    exact write
  have done := calc_effect c s live
  have alive := calc_active c s live
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact alive)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,calc_events c s live,done] at linked
  exact linked

#print axioms calc_events
#print axioms calc_active
#print axioms calc_linked

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper.Follow
