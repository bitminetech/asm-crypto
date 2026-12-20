import Proofs.KzgVerifyBlobKzgProof.X86Moves
import Proofs.KzgVerifyBlobKzgProof.X86Dispatch
import Proofs.BlsAggregate.X86Gate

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


open Crypto.BlsAggregate.X86_64 (parse_test parseTested)


def failurePC : Phase → Nat
  | .commitment => 260
  | .parse => 225
  | .proof => 280
  | .verify => 220

def lowTest : Instr := ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩

def lowResult (s : Cpu) :=
  (s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.regs.get .rax)) s.undefBit.1 s.flags)).setRip
    (s.rip + 2#64)

theorem low_effect (s : Cpu) (live : s.ms = none) : step lowTest s = lowResult s := by
  simp [lowTest,lowResult,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.getReg]

def testOps : Phase → List Instr
  | .commitment => [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 173,6⟩]
  | .parse => [lowTest,⟨.jcc .ne 116,2⟩]
  | _ => [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 82,2⟩]

theorem test_checked (fast : Bool) (c : Phase) (check : c ≠ .verify) :
    checkFragment fast (returnPC c) (testOps c) = true := by
  cases fast <;> cases c <;> first | contradiction | decide +kernel

def tested (c : Phase) (s : Cpu) :=
  match c with
  | .parse => {lowResult s with rip := s.rip + if Cc.ne.eval (lowResult s).flags then 120#64 else 4#64}
  | .commitment => {parseTested s with rip := s.rip + if s.regs.get .rax = 0 then 9#64 else 182#64}
  | _ => {parseTested s with rip := s.rip + if s.regs.get .rax = 0 then 5#64 else 87#64}

theorem test_effect (c : Phase) (localTest : c ≠ .verify) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + BitVec.ofNat 64 (failurePC c - returnPC c)) = true) :
    execute (testOps c) s = tested c s := by
  have condition : Cc.ne.eval (parseTested s).flags = !(s.regs.get .rax == 0#64) := by
    simp [parseTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
  cases c <;> simp only [testOps,execute,List.foldl_cons,List.foldl_nil,parse_test _ live,low_effect _ live]
  case verify => contradiction
  case parse =>
    rw [step_jcc _ _ (by exact live) (fun _ => by simp only [lowResult,Cpu.setRip,BitVec.add_assoc];exact target)]
    simp only [tested,lowResult,Cpu.setRip,BitVec.add_assoc]
    split <;> rfl
  all_goals
    rw [step_jcc _ _ (by exact live) (fun _ => by simp only [parseTested,BitVec.add_assoc];exact target)]
    rw [condition]
    simp only [tested,parseTested,BitVec.add_assoc]
    by_cases h : s.regs.get .rax = 0#64 <;> simp [h]

theorem low_status (s : Cpu) (h : s.regs.get .rax = 0 ∨ s.regs.get .rax = 10) :
    (tested .parse s).rip = s.rip + if s.regs.get .rax = 0 then 4#64 else 120#64 := by
  rcases h with ok | bad <;> simp (config := {decide := true})
    [*,tested,lowResult,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Cpu.setRip,
      Cpu.setFlags,Cpu.undefBit]

def testLog (c : Phase) (s : Cpu) := record s.rip (testOps c) [[],[]]

theorem test_events (c : Phase) (s : Cpu) (live : s.ms = none) :
    observations (testOps c) s = testLog c s := by
  cases c <;> simp only [testOps,observations,testLog,record,parse_test _ live,low_effect _ live] <;> rfl

theorem test_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu} (c : Phase)
    (localTest : c ≠ .verify) (pc : s.rip = base + BitVec.ofNat 64 (returnPC c)) (live : s.ms = none)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth)
    (target : canonical (base + BitVec.ofNat 64 (failurePC c)) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (testLog c s) (tested c s) := by
  have check := test_checked fast c localTest
  have data : DataGrants auth (testOps c) s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [test_events c s live,testLog] at member
    have j := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
    simp at j
  have done := test_effect c localTest s live (by rw [pc,BitVec.add_assoc]; cases c <;> first | contradiction | exact target)
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done]; cases c <;> exact live)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,test_events c s live,done] at linked
  exact linked

#print axioms low_effect
#print axioms low_status
#print axioms test_checked
#print axioms test_effect
#print axioms test_events
#print axioms test_linked

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper
