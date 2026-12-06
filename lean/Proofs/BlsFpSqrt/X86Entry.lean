import Proofs.BlsFpSqrt.X86Invocation
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305.X86_64
  (execute_append callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state leaWord lea_word_effect move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def loadExponent : Instr := ⟨.lea .q .rdx (relative 69465#64), 7⟩
def arguments : List Instr := [move .rbx .rdi, move .rbp .rsi, leaWord .rdi .rsp 0 4, loadExponent]
def entry : List Instr := callerEnter 104#64 4 ++ arguments

theorem entry_checked : enter.mapM decodeChunk = some entry := by decide +kernel

def entered (s : Cpu) : Cpu := execute entry s

structure Prepared (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + 31#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 152#64
  memory : out.mem = pushedMemory s 6
  candidate : out.regs.get .rdi = (candidateArea s).base
  input : out.regs.get .rsi = (inputArea s).base
  power : out.regs.get .rdx = (exponentArea s.rip).base
  savedOutput : out.regs.get .rbx = (outputArea s).base
  savedInput : out.regs.get .rbp = (inputArea s).base

private theorem exponent_effect (s : Cpu) (live : s.ms = none) :
    step loadExponent s = { s with
      regs := s.regs.set .rdx (s.rip + 7#64 + 69465#64)
      rip := s.rip + 7#64 } := by
  unfold loadExponent
  rw [step_lea _ _ _ live rfl]
  simp [Value.writeView_q, relative, Ea.offset, BitVec.add_comm]

theorem prepare (s : Cpu) (live : s.ms = none) : Prepared s (entered s) := by
  let start := enteredCaller s 104#64 4
  obtain ⟨running, pc, regs, memory⟩ := entered_caller_state s 104#64 4
  change start.ms = s.ms at running
  change start.rip = s.rip + (10#64 + 4#64) at pc
  change start.regs = s.regs.set .rsp (callerStack s 104#64) at regs
  change start.mem = pushedMemory s 6 at memory
  have alive : start.ms = none := running.trans live
  unfold entered entry
  rw [execute_append, caller_enter_execution _ _ _ live]
  change Prepared s (execute arguments start)
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ _ _ alive, move_effect _ _ _ (by exact alive),
    lea_word_effect _ _ _ _ _ (by exact alive), exponent_effect _ (by exact alive)]
  constructor <;>
    simp (config := {decide := true}) [alive, pc, regs, memory, Regs.get_set_ne, candidate_address,
      callerStack, BitVec.sub_sub, inputArea, outputArea, exponentArea, x86ExponentDelta,
      BitVec.add_assoc]

end Crypto.BlsFpSqrt.X86_64
