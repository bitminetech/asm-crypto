import Proofs.BlsFp6MulV.X86Code
import Proofs.BlsFp2MulNr.X86Equal

namespace Crypto.BlsFp6MulV.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (keepPointers remembered remember_effect lea_reg)
open Crypto.Poly1305.X86_64
  (execute_append enteredCaller entered_caller_state caller_enter_execution callerStack)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def input (s : Cpu) := s.regs.get .rsi
def output (s : Cpu) := s.regs.get .rdi
def temporary (s : Cpu) := s.regs.get .rsp - 152#64
def callee (base : Val) : Val := base + BitVec.ofInt 64 x86CalleeDelta
def resume (base : Val) : Val := base + 36#64
def arguments (s : Cpu) := execute prepare s

def entered (base : Val) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
           mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base)
           rip := callee base }

def child (s : Cpu) : Cpu := entered s.rip (arguments s)
def afterChild (s : Cpu) := Crypto.BlsFp2MulNr.X86_64.complete (child s)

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
  rw [arguments, prepare, execute_append, execute_append, caller_enter_execution s _ _ live]
  let frame := enteredCaller s 104#64 4
  obtain ⟨state, pc, regs, mem⟩ := entered_caller_state s 104#64 4
  have wake : frame.ms = none := state.trans live
  rw [remember_effect _ wake]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [lea_reg _ .rdi .rsp 0 4 (by exact wake), lea_reg _ .rsi .rbp 192 7 (by exact wake)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, mem, wake⟩ <;>
    simp (config := {decide := true}) [input, output, temporary, remembered, Regs.get_set_ne,
      frame, callerStack, BitVec.add_assoc, BitVec.sub_sub, pc, regs]

theorem call_effect (s : Cpu)
    (p : Prepared s (arguments s)) (valid : canonical (callee s.rip) = true) :
    step call (arguments s) = child s := by
  have target : (arguments s).rip + 5#64 + BitVec.ofInt 64 (x86CalleeDelta - x86CallOffset - 5) =
      callee s.rip := by rw [p.pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have back : (arguments s).rip + 5#64 = resume s.rip := by rw [p.pc, BitVec.add_assoc]; rfl
  have canonicalTarget : canonical ((arguments s).rip + 5#64 + BitVec.ofInt 64 (x86CalleeDelta - x86CallOffset - 5)) = true :=
    target ▸ valid
  rw [call, step_call_rel _ p.live canonicalTarget, child, entered, target, back]
  rfl

theorem called_return (s : Cpu) : (child s).mem.readSize .q ((child s).regs.get .rsp) = resume s.rip := by
  simp only [child, entered, Regs.get_set_same]
  exact readSize_writeSize_q _ _ _

theorem called_register (s : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (child s).regs.get r = (arguments s).regs.get r := by
  simp [child, entered, Regs.get_set_ne, Ne.symm other]

end Crypto.BlsFp6MulV.X86_64
