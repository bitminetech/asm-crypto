import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Proofs.BlsFp6Sub.X86Code
import Proofs.BlsFp2Add.X86Entry

namespace Crypto.BlsFp6Sub.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state)
open Crypto.BlsFp2Add.X86_64 (lea_reg remembered remember_effect)

def calleeAddr (base : Val) : Val := base + BitVec.ofInt 64 x86ReferenceDelta

def resume (base : Val) (lane : Fin 3) : Val :=
  base + BitVec.ofNat 64 (callOffset lane + 5)

def called (base : Val) (lane : Fin 3) (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base lane)
    rip := calleeAddr base }

theorem call_effect (base : Val) (lane : Fin 3) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (callOffset lane))
    (target : canonical (calleeAddr base) = true) :
    step (callInstruction lane) s = called base lane s := by
  have dest : s.rip + 5#64 +
      BitVec.ofInt 64 (x86ReferenceDelta - (callOffset lane : Int) - 5) = calleeAddr base := by
    fin_cases lane <;> simp [pc, callOffset, calleeAddr, x86ReferenceDelta, BitVec.add_assoc]
  have resumed : s.rip + 5#64 = resume base lane := by
    simp [pc, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have canonicalTarget : canonical (s.rip + 5#64 +
      BitVec.ofInt 64 (x86ReferenceDelta - (callOffset lane : Int) - 5)) = true := dest ▸ target
  rw [callInstruction, step_call_rel _ live canonicalTarget, called, dest, resumed]
  rfl

theorem called_read_return (base : Val) (lane : Fin 3) (s : Cpu) :
    (called base lane s).mem.readSize .q ((called base lane s).regs.get .rsp) = resume base lane := by
  simp only [called, Regs.get_set_same]
  exact readSize_writeSize_q _ _ _

theorem called_reg (base : Val) (lane : Fin 3) (s : Cpu) (r : GPR) (h : r ≠ .rsp) :
    (called base lane s).regs.get r = s.regs.get r := by
  simp [called, Regs.get_set_ne, Ne.symm h]

def argLength (lane : Fin 3) : Val :=
  if lane.val = 0 then 11 else if lane.val = 1 then 13 else 22

def withArguments (lane : Fin 3) (s : Cpu) : Cpu :=
  {s with
    regs := ((s.regs.set .rdi (s.regs.get .rbx + argOffset lane)).set
      .rsi (s.regs.get .rbp + argOffset lane)).set .rdx (s.regs.get .r12 + argOffset lane)
    rip := s.rip + argLength lane}

set_option maxRecDepth 8192 in
theorem args_effect (lane : Fin 3) (s : Cpu) (live : s.ms = none) :
    execute (args lane) s = withArguments lane s := by
  fin_cases lane <;>
    simp (config := {decide := true}) [args, execute, withArguments, argOffset, argLength,
      lea_reg, live, Regs.get_set_ne, BitVec.add_assoc]
  all_goals rfl

theorem args_memory (lane : Fin 3) (s : Cpu) (live : s.ms = none) :
    (execute (args lane) s).mem = s.mem := by
  have unchanged := congrArg Cpu.mem (args_effect lane s live)
  exact unchanged

theorem prepare_lower (s : Cpu) (live : s.ms = none) :
    execute enter s = withArguments 0 (remembered (enteredCaller s 8#64 4)) := by
  have splitCode (x y : List Instr) (start : Cpu) :
      execute (x ++ y) start = execute y (execute x start) := by
    simp only [execute, List.foldl_append]
  have wake : (enteredCaller s 8#64 4).ms = none := (entered_caller_state s 8#64 4).1.trans live
  simp only [enter, splitCode, caller_enter_execution s _ _ live, remember_effect _ wake]
  exact args_effect 0 _ wake

end Crypto.BlsFp6Sub.X86_64
