import Proofs.BlsAggregate.X86Frame
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move leaWord lea_word_effect)

open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (execute_append move_effect)

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def initial := callerEnter 872#64 7 ++ [move .rbx .rdi, move .rbp .rsi,
  loadWord .r12 .rbx 8 4, loadWord .r13 .rbx 16 4]
def emptyGate : List Instr := [⟨.bin .test .q (.reg .r13) (.reg .r13),3⟩,⟨.jcc .e 386#64,6⟩]
theorem capture_bytes : capture = initial ++ emptyGate := by decide +kernel

structure Initialized (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 920#64
  source : t.regs.get .rbx = s.regs.get .rdi
  outputSaved : t.regs.get .rbp = s.regs.get .rsi
  offset : t.regs.get .r12 = (pushedMemory s 6).readSize .q (s.regs.get .rdi + 8#64)
  count : t.regs.get .r13 = (pushedMemory s 6).readSize .q (s.regs.get .rdi + 16#64)
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 31#64

theorem initial_effect (s : Cpu) (live : s.ms = none) : Initialized s (execute initial s) := by
  rw [initial, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 872#64 7
  constructor <;>
    simp (config := {decide := true}) [execute, move_effect, load_word_effect, alive, live, atMoves,
      registers, memory, Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack,
      BitVec.sub_sub, BitVec.add_assoc]

structure EmptyBranch (s t : Cpu) : Prop where
  pc : t.rip = s.rip + if s.regs.get .r13 = 0#64 then 395#64 else 9#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem
  live : t.ms = none

def countTested (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .r13) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem count_test (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .test .q (.reg .r13) (.reg .r13),3⟩ s = countTested s := by
  simp [countTested, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,Value.trunc]
  congr 1
  bv_kernel

theorem empty_branch (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 395#64) = true) :
    EmptyBranch s (execute emptyGate s) := by
  have pc : (countTested s).rip + 6#64 + 386#64 = s.rip + 395#64 := by
    simp only [countTested,BitVec.add_assoc]; rfl
  simp only [emptyGate,execute,List.foldl_cons,List.foldl_nil,count_test _ live]
  rw [step_jcc _ _ (show (countTested s).ms = none from live) (by intro _; rwa [pc])]
  have condition : Cc.e.eval (countTested s).flags = (s.regs.get .r13 == 0#64) := by
    simp [countTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
    bv_kernel
  rw [condition]
  refine ⟨?_,rfl,rfl,live⟩
  change (if (s.regs.get .r13 == 0#64) then (countTested s).rip + 6#64 + 386#64
    else (countTested s).rip + 6#64) = _
  rw [pc]
  by_cases h : s.regs.get .r13 = 0#64 <;> simp [h,countTested,BitVec.add_assoc]

#print axioms capture_bytes
#print axioms initial_effect
#print axioms count_test
#print axioms empty_branch

end Crypto.BlsAggregate.X86_64
