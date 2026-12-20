import Proofs.Poly1305.X86MacFragments
import Proofs.KzgVerifyBlobKzgProof.X86Test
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


open Crypto.Poly1305.X86_64 (leaWord lea_word_effect step_add_operand)
def bump : Instr := ⟨.bin .add .q (.reg .r14) (.imm 8),4⟩

theorem bump_effect (s : Cpu) (live : s.ms = none) :
    step bump s = {s with regs := s.regs.set .r14 (s.regs.get .r14 + 8), flags := Flags.add .q (s.regs.get .r14) 8 s.flags, rip := s.rip + 4} := by
  rw [bump,step_add_operand _ _ _ _ live rfl]
  rfl

def countArg : Instr := ⟨.lea .q .rsi {ripRel := true, disp := 8476},7⟩

theorem count_effect (s : Cpu) (live : s.ms = none) :
    step countArg s = {s with regs := s.regs.set .rsi (s.rip + 8483), rip := s.rip + 7} := by
  rw [countArg,step_lea _ _ _ live rfl]
  simp [Ea.offset,Value.writeView_q,BitVec.add_assoc]

def argsOps : Phase → List Instr
  | .commitment => [bump,leaWord .rdi .r12 0 4,leaWord .rsi .r14 131072 7]
  | .parse => [⟨.mov .q (.reg .rdx) (.reg .r14),3⟩,⟨.mov .q (.reg .rdi) (.reg .rbp),3⟩,countArg]
  | .proof => [leaWord .rdi .r13 0 4,leaWord .rsi .r14 131216 7]
  | .verify => [leaWord .rdi .rbx 1179936 7,leaWord .rsi .r14 131072 7,⟨.mov .q (.reg .rdx) (.reg .r15),3⟩]

theorem args_checked (fast : Bool) (c : Phase) : checkFragment fast (argPC c) (argsOps c) = true := by
  cases fast <;> cases c <;> decide +kernel

def arguments (c : Phase) (s : Cpu) : Cpu := match c with
  | .commitment =>
    let work := s.regs.get .r14 + 8
    {s with regs := ((s.regs.set .r14 work).set .rdi (s.regs.get .r12)).set .rsi (work + 131072)
            flags := Flags.add .q (s.regs.get .r14) 8 s.flags, rip := s.rip + 15}
  | .parse =>
    {s with regs := ((s.regs.set .rdx (s.regs.get .r14)).set .rdi (s.regs.get .rbp)).set .rsi (s.rip+8489)
            rip := s.rip+13}
  | .proof =>
    {s with regs := (s.regs.set .rdi (s.regs.get .r13)).set .rsi (s.regs.get .r14 + 131216), rip := s.rip+11}
  | .verify =>
    {s with regs := ((s.regs.set .rdi (s.regs.get .rbx + 1179936)).set .rsi (s.regs.get .r14 + 131072)).set
                      .rdx (s.regs.get .r15), rip := s.rip+17}

theorem args_effect (c : Phase) (s : Cpu) (live : s.ms = none) :
    execute (argsOps c) s = arguments c s := by
  cases c <;> simp (disch := exact live) only [argsOps,execute,List.foldl_cons,List.foldl_nil,
    bump_effect,lea_word_effect,move_q,count_effect]
  all_goals simp (config := {decide := true}) [arguments,Regs.get_set_ne,BitVec.add_assoc]

def argRows (c : Phase) : Crypto.BlsXmd.X86_64.Rows :=
  match c with
  | .proof => [[],[]]
  | _ => [[],[],[]]

def argsLog (c : Phase) (s : Cpu) := record s.rip (argsOps c) (argRows c)

theorem args_events (c : Phase) (s : Cpu) (live : s.ms = none) :
    observations (argsOps c) s = argsLog c s := by
  cases c <;> simp (disch := exact live) only [argsOps,observations,argsLog,argRows,record,
    bump_effect,lea_word_effect,move_q]
  all_goals simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,dataAccesses,bump,
    leaWord,countArg,operandAccess]

theorem args_active (c : Phase) (s : Cpu) (live : s.ms = none) : (arguments c s).ms = none := by
  cases c <;> simp [arguments,live]

theorem args_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu} (c : Phase)
    (pc : s.rip = base + BitVec.ofNat 64 (argPC c)) (live : s.ms = none)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth) :
    LinkedReplay (profileWrapperFamily fast base) auth s (argsLog c s) (arguments c s) := by
  have check := args_checked fast c
  have data : DataGrants auth (argsOps c) s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [args_events c s live,argsLog] at member
    have j := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
    cases c <;> simp [argRows] at j
  have done := args_effect c s live
  have alive := args_active c s live
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (by rw [done];exact alive)
  have linked := profile_wrapper_linked run
  rw [replay_observes run,args_events c s live,done] at linked
  exact linked

#print axioms bump_effect
#print axioms count_effect
#print axioms args_checked
#print axioms args_effect
#print axioms args_events
#print axioms args_active
#print axioms args_linked

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper
