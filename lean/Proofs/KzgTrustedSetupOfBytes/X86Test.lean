import Proofs.KzgTrustedSetupOfBytes.X86Init
import Proofs.BlsAggregate.X86Gate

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

open Crypto.BlsAggregate.X86_64 (parse_test parseTested)
open Crypto.BlsXmd.X86_64 (branch)

def testOps (c : Series) : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,
    ⟨.jcc .ne (BitVec.ofNat 64 (281 - bumpPC c)),match c with | .lagrange => 6 | _ => 2⟩]

theorem test_checked (fast : Bool) (c : Series) :
    checkFragment fast (returnPC c) (testOps c) = true := by
  cases fast <;> cases c <;> decide +kernel

def tested (c : Series) (s : Cpu) :=
  {parseTested s with rip := s.rip + if s.regs.get .rax = 0 then BitVec.ofNat 64 (bumpPC c - returnPC c) else BitVec.ofNat 64 (281 - returnPC c)}

theorem test_effect (c : Series) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + BitVec.ofNat 64 (281 - returnPC c)) = true) :
    execute (testOps c) s = tested c s := by
  have condition : Cc.ne.eval (parseTested s).flags = !(s.regs.get .rax == 0#64) := by
    simp [parseTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
  cases c <;> simp only [testOps,execute,List.foldl_cons,List.foldl_nil,parse_test _ live]
  · rw [long_branch _ _ _ (by exact live) (by simpa [parseTested,BitVec.add_assoc,returnPC,bumpPC] using target)]
    rw [condition]
    by_cases h : s.regs.get .rax = 0#64 <;> simp [tested,h,parseTested,returnPC,bumpPC,BitVec.add_assoc]
  all_goals
    rw [branch _ _ _ (by exact live) (by simpa [parseTested,BitVec.add_assoc,returnPC,bumpPC] using target)]
    rw [condition]
    by_cases h : s.regs.get .rax = 0#64 <;> simp [tested,h,parseTested,returnPC,bumpPC,BitVec.add_assoc]

def testLog (c : Series) (s : Cpu) := record s.rip (testOps c) [[],[]]

theorem test_events (c : Series) (s : Cpu) (live : s.ms = none) :
    observations (testOps c) s = testLog c s := by
  simp only [testOps,observations,testLog,record,parse_test _ live]
  rfl

theorem test_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu} (c : Series)
    (pc : s.rip = base + BitVec.ofNat 64 (returnPC c)) (live : s.ms = none)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth)
    (target : canonical (base + 281#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (testLog c s) (tested c s) := by
  have check := test_checked fast c
  have data : DataGrants auth (testOps c) s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [test_events c s live,testLog] at member
    have j := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
    simp at j
  have done := test_effect c s live (by rw [pc,BitVec.add_assoc]; cases c <;> exact target)
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done]; exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,test_events c s live,done] at linked
  exact linked

#print axioms test_checked
#print axioms test_effect
#print axioms test_events
#print axioms test_linked

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper
