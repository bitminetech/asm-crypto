import Proofs.BlsFp6MulVStandard.Code

namespace Crypto.BlsFp6MulVStandard.X86_64

open X86 Image
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (move move_effect lea_reg)
open Crypto.Poly1305.X86_64
  (execute_append enteredCaller entered_caller_state caller_enter_execution callerStack)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def input (s : Cpu) := s.regs.get .rdi
def output (s : Cpu) := s.regs.get .rsi
def temporary (s : Cpu) := s.regs.get .rsp - 152#64
def delta (accelerated : Bool) := if accelerated then x86ShaCalleeDelta else x86CalleeDelta
def callee (accelerated : Bool) (base : Val) : Val := base + BitVec.ofInt 64 (delta accelerated)
def resume (base : Val) : Val := base + 36#64
def arguments (s : Cpu) := execute prepare s

def entered (accelerated : Bool) (base : Val) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
           mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base)
           rip := callee accelerated base }

def child (accelerated : Bool) (s : Cpu) : Cpu := entered accelerated s.rip (arguments s)

structure Prepared (s t : Cpu) : Prop where
  target : output t = temporary s
  source : input t = input s + 192#64
  rsp : t.regs.get .rsp = temporary s
  pc : t.rip = s.rip + 31#64
  savedDst : t.regs.get .rbx = output s
  savedSrc : t.regs.get .rbp = input s
  mem : t.mem = pushedMemory s 6
  live : t.ms = none

set_option maxRecDepth 10000 in
theorem prepared (s : Cpu) (live : s.ms = none) : Prepared s (arguments s) := by
  rw [arguments, prepare, execute_append, caller_enter_execution s _ _ live]
  let frame := enteredCaller s 104#64 4
  obtain ⟨state, pc, regs, mem⟩ := entered_caller_state s 104#64 4
  have wake : frame.ms = none := state.trans live
  change Prepared s (execute [move .rbx .rsi, move .rbp .rdi,
    ⟨.lea .q .rdi (Crypto.ChaCha20.X86_64.fromReg .rbp 192), 7⟩,
    ⟨.lea .q .rsi (Crypto.ChaCha20.X86_64.fromReg .rsp 0), 4⟩] frame)
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rsi wake, move_effect _ .rbp .rdi (by exact wake),
    lea_reg _ .rdi .rbp 192 7 (by exact wake), lea_reg _ .rsi .rsp 0 4 (by exact wake)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, mem, wake⟩ <;>
    simp (config := {decide := true}) [input, output, temporary, Regs.get_set_ne,
      frame, callerStack, BitVec.add_assoc, BitVec.sub_sub, pc, regs]

theorem call_effect (accelerated : Bool) (s : Cpu)
    (p : Prepared s (arguments s)) (valid : canonical (callee accelerated s.rip) = true) :
    step (branch accelerated) (arguments s) = child accelerated s := by
  have target : (arguments s).rip + 5#64 + BitVec.ofInt 64 (delta accelerated - x86CallOffset - 5) =
      callee accelerated s.rip := by cases accelerated <;> rw [p.pc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  have back : (arguments s).rip + 5#64 = resume s.rip := by rw [p.pc, BitVec.add_assoc]; rfl
  have canonicalTarget : canonical ((arguments s).rip + 5#64 + BitVec.ofInt 64 (delta accelerated - x86CallOffset - 5)) = true :=
    target ▸ valid
  rw [branch, ← show delta accelerated = (if accelerated then x86ShaCalleeDelta else x86CalleeDelta) from rfl, step_call_rel _ p.live canonicalTarget, child, entered, target, back]
  rfl

theorem called_return (accelerated : Bool) (s : Cpu) : (child accelerated s).mem.readSize .q ((child accelerated s).regs.get .rsp) = resume s.rip := by
  simp only [child, entered, Regs.get_set_same]
  exact readSize_writeSize_q _ _ _

theorem called_register (accelerated : Bool) (s : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (child accelerated s).regs.get r = (arguments s).regs.get r := by
  simp [child, entered, Regs.get_set_ne, Ne.symm other]

end Crypto.BlsFp6MulVStandard.X86_64
