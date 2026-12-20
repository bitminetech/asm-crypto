import Proofs.KzgChallenge.X86Setup
import Proofs.BlsXmd.X86Record
import Proofs.KzgVerifyBlobKzgProof.X86Prologue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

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


open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.BlsXmd.X86_64 (record record_data)

def moves : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdi),3⟩,⟨.mov .q (.reg .rbp) (.reg .rsi),3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rdx),3⟩,⟨.mov .q (.reg .r13) (.reg .rcx),3⟩,
   ⟨.mov .q (.reg .r14) (.reg .r8),3⟩,⟨.mov .q (.reg .r15) (.reg .r9),3⟩]

theorem moves_checked (fast : Bool) : checkFragment fast 14 moves = true := by
  cases fast <;> decide +kernel

def moved (s : Cpu) :=
  let r := ((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12 (s.regs.get .rdx)
  let r := (r.set .r13 (s.regs.get .rcx)).set .r14 (s.regs.get .r8)
  {s with regs := r.set .r15 (s.regs.get .r9), rip := s.rip+18#64}

theorem moves_effect (s : Cpu) (live : s.ms = none) : X86.run moves s = moved s := by
  simp (disch := exact live) only [moves,X86.run,List.foldl_cons,List.foldl_nil,move_q]
  simp (config := {decide := true}) [moved,Regs.get_set_ne,BitVec.add_assoc]

def moveLog (s : Cpu) := record s.rip moves [[],[],[],[],[],[]]

theorem moves_events (s : Cpu) (live : s.ms = none) :
    observations moves s = moveLog s := by
  simp (disch := exact live) only [moves,observations,moveLog,record,move_q]
  rfl

theorem moves_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 14#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base auth) :
    LinkedReplay (profileWrapperFamily fast base) auth s (moveLog s) (moved s) := by
  have check := moves_checked fast
  have data : DataGrants auth moves s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [moves_events s live,moveLog] at member
    have h := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
    simp at h
  have done : execute moves s = moved s := moves_effect s live
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,moves_events s live,done] at linked
  exact linked

#print axioms moves_checked
#print axioms moves_effect
#print axioms moves_events
#print axioms moves_linked

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper
