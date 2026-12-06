import Proofs.BlsFpInverse.ImageFacts
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

namespace Crypto.BlsFpInverse.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305.X86_64
  (execute_append callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def exponentAt (base : Val) : Val := base + BitVec.ofNat 64 x86ExponentDelta
def powAt (base : Val) : Val := base + BitVec.ofInt 64 x86PowDelta

def loadExponent : Instr := ⟨.lea .q .rdx (relative (BitVec.ofNat 64 (x86ExponentDelta - 30))), 7⟩
def arguments : List Instr := [move .rax .rdi, move .rdi .rsi, move .rsi .rax, loadExponent]
def entry : List Instr := callerEnter 8#64 4 ++ arguments

theorem entry_checked :
    (x86Instructions.take 11).mapM Crypto.BlsFpSqrt.X86_64.decodeChunk = some entry := by
  decide +kernel

def entered (s : Cpu) : Cpu := execute entry s

structure Prepared (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + 30#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 56#64
  memory : out.mem = pushedMemory s 6
  output : out.regs.get .rdi = s.regs.get .rsi
  input : out.regs.get .rsi = s.regs.get .rdi
  exponent : out.regs.get .rdx = exponentAt s.rip

private theorem exponent_effect (s : Cpu) (live : s.ms = none) :
    step loadExponent s = {s with
      regs := s.regs.set .rdx (s.rip + 7#64 + BitVec.ofNat 64 (x86ExponentDelta - 30))
      rip := s.rip + 7#64} := by
  unfold loadExponent
  rw [step_lea _ _ _ live rfl]
  simp [Value.writeView_q, relative, Ea.offset, BitVec.add_comm]

theorem prepare (s : Cpu) (live : s.ms = none) : Prepared s (entered s) := by
  let start := enteredCaller s 8#64 4
  obtain ⟨running, pc, regs, memory⟩ := entered_caller_state s 8#64 4
  change start.ms = s.ms at running
  change start.rip = s.rip + (10#64 + 4#64) at pc
  change start.regs = s.regs.set .rsp (callerStack s 8#64) at regs
  change start.mem = pushedMemory s 6 at memory
  have alive : start.ms = none := running.trans live
  unfold entered entry
  rw [execute_append, caller_enter_execution _ _ _ live]
  change Prepared s (execute arguments start)
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rax .rdi alive]
  rw [move_effect _ .rdi .rsi (by exact alive)]
  rw [move_effect _ .rsi .rax (by exact alive)]
  rw [exponent_effect _ (by exact alive)]
  constructor <;>
    simp (config := {decide := true}) [alive, pc, regs, memory, Regs.get_set_ne,
      callerStack, BitVec.sub_sub, exponentAt, x86ExponentDelta, BitVec.add_assoc]

end Crypto.BlsFpInverse.X86_64
