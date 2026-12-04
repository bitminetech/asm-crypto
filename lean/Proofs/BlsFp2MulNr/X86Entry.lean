import Proofs.BlsFp2MulNr.X86Code
import X86.Effects

namespace Crypto.BlsFp2MulNr.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (keepPointers remembered remember_effect lea_reg)
open Crypto.Poly1305.X86_64
  (execute_append enteredCaller entered_caller_state caller_enter_execution callerStack)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def input (s : Cpu) := s.regs.get .rsi
def output (s : Cpu) := s.regs.get .rdi
def temporary (s : Cpu) := s.regs.get .rsp - 104#64

inductive CallSite
  | difference
  | sum

def CallSite.offset : CallSite → Nat
  | .difference => x86SubCallOffset
  | .sum => x86AddCallOffset

def CallSite.delta : CallSite → Int
  | .difference => x86SubDelta
  | .sum => x86AddDelta

def CallSite.op : CallSite → Instr
  | .difference => subtractCall
  | .sum => additionCall

def CallSite.callee (site : CallSite) (base : Val) : Val := base + BitVec.ofInt 64 site.delta
def CallSite.resume (site : CallSite) (base : Val) : Val := base + BitVec.ofNat 64 (site.offset + 5)

def CallSite.entered (site : CallSite) (base : Val) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
           mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (site.resume base)
           rip := site.callee base }

theorem call_effect (site : CallSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (valid : canonical (site.callee base) = true) :
    step site.op s = site.entered base s := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (site.delta - site.offset - 5) = site.callee base := by
    cases site <;> rw [pc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  have back : s.rip + 5#64 = site.resume base := by
    rw [pc, CallSite.resume, BitVec.ofNat_add, BitVec.add_assoc]
  have canonicalTarget : canonical (s.rip + 5#64 + BitVec.ofInt 64 (site.delta - site.offset - 5)) = true :=
    target ▸ valid
  have op : site.op = ⟨.call (.rel (BitVec.ofInt 64 (site.delta - site.offset - 5))), 5⟩ := by
    cases site <;> rfl
  rw [op, step_call_rel _ live canonicalTarget, CallSite.entered, target, back]
  rfl

theorem called_return (site : CallSite) (base : Val) (s : Cpu) :
    (site.entered base s).mem.readSize .q ((site.entered base s).regs.get .rsp) = site.resume base := by
  simp only [CallSite.entered, Regs.get_set_same]
  exact readSize_writeSize_q _ _ _

theorem called_register (site : CallSite) (base : Val) (s : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (site.entered base s).regs.get r = s.regs.get r := by
  simp [CallSite.entered, Regs.get_set_ne, Ne.symm other]

structure Prepared (s t : Cpu) : Prop where
  target : output t = temporary s
  left : input t = input s
  right : t.regs.get .rdx = input s + 48#64
  rsp : t.regs.get .rsp = temporary s
  pc : t.rip = s.rip + 32#64
  savedDst : t.regs.get .rbx = output s
  savedSrc : t.regs.get .rbp = input s
  mem : t.mem = pushedMemory s 6
  live : t.ms = none

set_option maxRecDepth 10000 in
theorem prepared (s : Cpu) (live : s.ms = none) : Prepared s (execute beforeSub s) := by
  rw [beforeSub, execute_append, execute_append, caller_enter_execution s _ _ live]
  let frame := enteredCaller s 56#64 4
  obtain ⟨state, pc, regs, mem⟩ := entered_caller_state s 56#64 4
  have wake : frame.ms = none := state.trans live
  rw [remember_effect _ wake]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [lea_reg _ .rdi .rsp 0 4 (by exact wake), lea_reg _ .rsi .rbp 0 4 (by exact wake),
    lea_reg _ .rdx .rbp 48 4 (by exact wake)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, mem, wake⟩ <;>
    simp (config := {decide := true}) [input, output, temporary, remembered, Regs.get_set_ne,
      frame, callerStack, BitVec.add_assoc, BitVec.sub_sub, pc, regs]

structure SumArgs (s t : Cpu) : Prop where
  target : output t = s.regs.get .rbx + 48#64
  left : input t = s.regs.get .rbp
  right : t.regs.get .rdx = s.regs.get .rbp + 48#64
  rsp : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = s.rip + 12#64
  mem : t.mem = s.mem
  live : t.ms = none

theorem sum_args (s : Cpu) (live : s.ms = none) : SumArgs s (execute beforeAdd s) := by
  simp only [beforeAdd, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_reg _ .rdi .rbx 48 4 live, lea_reg _ .rsi .rbp 0 4 (by exact live),
    lea_reg _ .rdx .rbp 48 4 (by exact live)]
  constructor <;> simp (config := {decide := true}) [input, output, Regs.get_set_ne, live, BitVec.add_assoc]

end Crypto.BlsFp2MulNr.X86_64
