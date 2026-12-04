import Proofs.BlsFp2Sub.X86Code
import X86.Effects

namespace Crypto.BlsFp2Sub.X86_64

open Crypto.BlsFp2Add.X86_64 (args callOffset enter keepPointers)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution)

def calleeAddr (base : Val) : Val := base + BitVec.ofInt 64 x86ReferenceDelta

def resume (base : Val) (upper : Bool) : Val :=
  base + BitVec.ofNat 64 (callOffset upper + 5)

def called (base : Val) (upper : Bool) (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base upper)
    rip := calleeAddr base }

theorem call_effect (base : Val) (upper : Bool) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (callOffset upper))
    (target : canonical (calleeAddr base) = true) :
    step (callInstruction upper) s = called base upper s := by
  have dest : s.rip + 5#64 +
      BitVec.ofInt 64 (x86ReferenceDelta - (callOffset upper : Int) - 5) = calleeAddr base := by
    cases upper <;> simp [pc, callOffset, calleeAddr, x86ReferenceDelta, BitVec.add_assoc]
  have resumed : s.rip + 5#64 = resume base upper := by
    simp [pc, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have canonicalTarget : canonical (s.rip + 5#64 +
      BitVec.ofInt 64 (x86ReferenceDelta - (callOffset upper : Int) - 5)) = true := dest ▸ target
  rw [callInstruction, step_call_rel _ live canonicalTarget, called, dest, resumed]
  rfl

theorem called_read_return (base : Val) (upper : Bool) (s : Cpu) :
    (called base upper s).mem.readSize .q ((called base upper s).regs.get .rsp) = resume base upper := by
  simp only [called, Regs.get_set_same]
  exact readSize_writeSize_q _ _ _

theorem called_reg (base : Val) (upper : Bool) (s : Cpu) (r : GPR) (h : r ≠ .rsp) :
    (called base upper s).regs.get r = s.regs.get r := by
  simp [called, Regs.get_set_ne, Ne.symm h]

theorem lea_reg (s : Cpu) (dst src : GPR) (disp : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.lea .q dst (fromReg src disp), len⟩ s =
      {s with regs := s.regs.set dst (s.regs.get src + disp), rip := s.rip + BitVec.ofNat 64 len} := by
  rw [step_lea _ _ _ live]
  · simp [fromReg, Ea.offset, Value.writeView_q]
  · rfl

def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩

theorem move_effect (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (move dst src) s = {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} := by
  rw [move, step_mov_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.writeView_q]

def argOffset (high : Bool) : Val := if high then 48 else 0
def argLength (high : Bool) : Val := if high then 13 else 11

def withArguments (high : Bool) (s : Cpu) : Cpu :=
  {s with
    regs := ((s.regs.set .rdi (s.regs.get .rbx + argOffset high)).set
      .rsi (s.regs.get .rbp + argOffset high)).set .rdx (s.regs.get .r12 + argOffset high)
    rip := s.rip + argLength high}

set_option maxRecDepth 8192 in
theorem args_effect (high : Bool) (s : Cpu) (live : s.ms = none) :
    execute (args high) s = withArguments high s := by
  cases high <;>
    simp (config := {decide := true}) [args, execute, withArguments, argOffset, argLength,
      lea_reg, live, Regs.get_set_ne, BitVec.add_assoc]
  all_goals rfl

def remembered (s : Cpu) : Cpu :=
  {s with
    regs := ((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12 (s.regs.get .rdx)
    rip := s.rip + 9#64}

theorem remember_effect (s : Cpu) (live : s.ms = none) :
    execute keepPointers s = remembered s := by
  have codeForm : keepPointers = [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx] := rfl
  rw [codeForm]
  simp (config := {decide := true}) [execute, remembered, move_effect, live, Regs.get_set_ne, BitVec.add_assoc]

theorem prepare_lower (s : Cpu) (live : s.ms = none) :
    execute enter s = withArguments false (remembered (enteredCaller s 8#64 4)) := by
  have splitCode (x y : List Instr) (start : Cpu) :
      execute (x ++ y) start = execute y (execute x start) := by
    simp only [execute, List.foldl_append]
  have wake : (enteredCaller s 8#64 4).ms = none := (entered_caller_state s 8#64 4).1.trans live
  simp only [enter, splitCode, caller_enter_execution s _ _ live, remember_effect _ wake]
  exact args_effect false _ wake

end Crypto.BlsFp2Sub.X86_64
