import Proofs.KzgTrustedSetupOfBytes.X86Args
import Proofs.ChaCha20.KernelBV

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
open Crypto.KzgBitReversal (Index reversed reverseWordLoop appendBit)

open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.BlsG1Neg.X86_64 (wrapper_form)
open Crypto.BlsXmd.X86_64 (branch)

def reverseStart : List Instr :=
  [⟨.mov .q (.reg .rax) (.reg .r15),3⟩,⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩,
   ⟨.mov .d (.reg .rcx) (.imm 12#64),5⟩]

def reverseBody : List Instr :=
  [leftShift,⟨.mov .q (.reg .rdx) (.reg .rax),3⟩,⟨.bin .and .d (.reg .rdx) (.imm 1),3⟩,
   ⟨.bin .or .q (.reg .rsi) (.reg .rdx),3⟩,⟨.shift .shr .q (.reg .rax) (.imm8 1),3⟩,
   ⟨.bin .sub .d (.reg .rcx) (.imm 1),3⟩,⟨.jcc .ne (-20#64),2⟩]

theorem reverse_checked (fast : Bool) :
    located fast 79 reverseStart = true ∧ located fast 89 reverseBody = true := by
  cases fast <;> decide +kernel

theorem reverse_form (ops : List Instr) (kind : ops = reverseStart ∨ ops = reverseBody) :
    ∀ i ∈ ops, Arithmetic i ∧ ∀ u, localAccesses u i = some [] := by
  intro i h
  rcases kind with rfl | rfl
  · simp only [reverseStart,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨.plain (wrapper_form (by decide +kernel)),fun _ => rfl⟩
  · simp only [reverseBody,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.shift,fun _ => rfl⟩
    all_goals exact ⟨.plain (wrapper_form (by decide +kernel)),fun _ => rfl⟩

theorem rev_start (s : Cpu) (live : s.ms = none) :
    let t := execute reverseStart s
    t.regs = ((s.regs.set .rax (s.regs.get .r15)).set .rsi 0).set .rcx 12 ∧
    t.rip = s.rip + 10#64 ∧ t.mem = s.mem ∧ t.ms = none := by
  simp only [reverseStart,execute,List.foldl_cons,List.foldl_nil,move_q _ _ _ _ live]
  simp (config := {decide := true}) [step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Value.writeView,Value.trunc,Size.mask,BitVec.add_assoc]

def bitOps : List Instr := reverseBody.take 5

theorem rev_bits (s : Cpu) (live : s.ms = none) :
    let t := execute bitOps s
    t.regs.get .rax = s.regs.get .rax >>> (1 : Nat) ∧
    t.regs.get .rsi = appendBit (s.regs.get .rax) (s.regs.get .rsi) ∧
    t.rip = s.rip + 15#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
    ∀ r, r ≠ .rsi → r ≠ .rdx → r ≠ .rax → t.regs.get r = s.regs.get r := by
  simp only [bitOps,reverseBody,List.take_succ_cons,List.take_zero,execute,List.foldl_cons,List.foldl_nil]
  rw [leftShift,step_shift_reg_nonzero _ _ _ _ live (by decide),move_q _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Value.writeView,Value.trunc,Size.mask,BitVec.add_assoc,
    Regs.get_set_ne,appendBit,show Flags.shiftCount .q 1#8 = 1 from rfl]
  refine ⟨?_,?_,?_⟩
  · bv_kernel
  · bv_kernel
  · intro r a b c
    simp [Regs.get_set_ne,Ne.symm a,Ne.symm b,Ne.symm c]

#print axioms reverse_checked
#print axioms reverse_form
#print axioms rev_start
#print axioms rev_bits

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper
