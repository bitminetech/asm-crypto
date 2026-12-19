import Proofs.KzgTrustedSetupOfBytes.X86Test

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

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


open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.BlsXmd.X86_64 (record record_data)

open Crypto.BlsXmd.X86_64 (rd readQ addRR)

open Crypto.BlsXmd.X86_64 (addRI cmpRI branch)

def bumpOps (c : Series) : List Instr :=
  [⟨.bin .add .q (.reg .r15) (.imm 1#64),4⟩,
   ⟨.bin .cmp .q (.reg .r15) (.imm (BitVec.ofNat 64 c.count)),match c with | .second => 4 | _ => 7⟩,
   ⟨.jcc .b (BitVec.ofNat 64 (loopPC c) - BitVec.ofNat 64 (nextPC c)),2⟩]

theorem bump_checked (fast : Bool) (c : Series) :
    checkFragment fast (bumpPC c) (bumpOps c) = true := by
  cases fast <;> cases c <;> decide +kernel

def bumped (c : Series) (s : Cpu) :=
  let n := s.regs.get .r15 + 1#64
  let f := Flags.add .q (s.regs.get .r15) 1#64 s.flags
  let jump := if n.toNat < c.count then loopPC c else nextPC c
  {s with regs := s.regs.set .r15 n
          flags := Flags.sub .q n (BitVec.ofNat 64 c.count) f
          rip := s.rip + (BitVec.ofNat 64 jump - BitVec.ofNat 64 (bumpPC c))}

theorem bump_effect (c : Series) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (BitVec.ofNat 64 (loopPC c) - BitVec.ofNat 64 (bumpPC c))) = true) :
    execute (bumpOps c) s = bumped c s := by
  have below (x y : Val) (f : Flags) :
      Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
    simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
  simp (disch := exact live) only [bumpOps,execute,List.foldl_cons,List.foldl_nil,addRI,cmpRI]
  rw [branch _ _ _ (by exact live) (by cases c <;> simpa [loopPC,nextPC,bumpPC,BitVec.add_assoc] using target)]
  cases c <;> simp (config := {decide := true}) [bumped,loopPC,bumpPC,nextPC,Series.count,below,
    BitVec.add_assoc]
  all_goals split <;> rfl

def bumpLog (c : Series) (s : Cpu) := record s.rip (bumpOps c) [[],[],[]]

theorem bump_events (c : Series) (s : Cpu) (live : s.ms = none) :
    observations (bumpOps c) s = bumpLog c s := by
  simp (disch := exact live) only [bumpOps,observations,bumpLog,record,addRI,cmpRI]
  cases c <;> rfl

theorem bump_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu} (c : Series)
    (pc : s.rip = base + BitVec.ofNat 64 (bumpPC c)) (live : s.ms = none)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth)
    (target : canonical (base + BitVec.ofNat 64 (loopPC c)) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (bumpLog c s) (bumped c s) := by
  have check := bump_checked fast c
  have data : DataGrants auth (bumpOps c) s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [bump_events c s live,bumpLog] at member
    have j := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
    simp at j
  have done := bump_effect c s live (by rw [pc,BitVec.add_assoc]; cases c <;> exact target)
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done]; exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,bump_events c s live,done] at linked
  exact linked

#print axioms bump_checked
#print axioms bump_effect
#print axioms bump_events
#print axioms bump_linked

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper
