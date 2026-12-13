import Proofs.BlsPsi2.X86ADXArguments

namespace Crypto.BlsPsi2.X86_64.ADX

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsPsi2.X86Memory (lea_reg)
open Crypto.BlsFpMul.X86_64 (mov)
open Crypto.HMACSHA256.X86_64 (move_reg)

theorem relative_address (s : Cpu) (r : GPR) (off : Val) (live : s.ms = none) :
    step (ripAddress r off) s = {s with
      regs := s.regs.set r (s.rip+7#64+off)
      rip := s.rip+7#64} := by
  simp [ripAddress,step,Cpu.stopped,live,Ea.addr,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView]

private theorem twelve (s : Cpu) (live : s.ms = none) :
    step scanLimit s = {s with regs := s.regs.set .rcx 12#64, rip := s.rip+5#64} := by
  rw [scanLimit,step_mov_reg_imm .d .rcx 12#64 live]
  rfl

set_option maxRecDepth 14000 in
theorem scale_arguments (s : Cpu) (live : s.ms = none) :
    let t := execute scaleArgs s
    Arguments s t 18#64 ∧ t.regs.get .rdx = s.regs.get .rbx+192#64 ∧
      t.regs.get .rdi = s.regs.get .rsp ∧ t.regs.get .rsi = s.rip+41854#64 := by
  dsimp only
  simp only [scaleArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [show step (moveAddress .rdi .rsp 0 4) s = _ from lea_reg s .rdi .rsp 0 4 live]
  rw [relative_address _ .rsi _ (by exact live)]
  rw [show step (moveAddress .rdx .rbx 192 7) _ = _ from lea_reg _ .rdx .rbx 192 7 (by exact live)]
  constructor
  · constructor <;>
      simp (config := {decide := true}) only [Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc] <;>
      first | rfl | exact live
  · simp (config := {decide := true}) only [Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc,
      show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
    repeat first | trivial | rfl | constructor

set_option maxRecDepth 14000 in
theorem select_arguments (s : Cpu) (y : Bool) (live : s.ms = none) :
    let t := execute (selectArgs y) s
    Arguments s t (if y then 16#64 else 15#64) ∧
      t.regs.get .rdi = (if y then s.regs.get .rbx+96#64 else s.regs.get .rbx) ∧
      t.regs.get .rsi = s.regs.get .rbx+192#64 ∧ t.regs.get .rcx = 12#64 := by
  cases y
  · dsimp only [Bool.false_eq_true,if_false]
    simp only [selectArgs,Bool.false_eq_true,if_false,execute,List.foldl_cons,List.foldl_nil]
    rw [show step (mov .rdi .rbx) s = _ from move_reg s .rdi .rbx 3 live]
    rw [show step (moveAddress .rsi .rbx 192 7) _ = _ from lea_reg _ .rsi .rbx 192 7 (by exact live)]
    rw [twelve _ (by exact live)]
    constructor
    · constructor <;> simp (config := {decide := true}) only [Regs.get_set_ne,BitVec.add_assoc] <;>
        first | rfl | exact live
    · simp (config := {decide := true}) only [Regs.get_set_same,Regs.get_set_ne]
      repeat first | trivial | rfl | constructor
  · dsimp only [if_true]
    simp only [selectArgs,if_true,execute,List.foldl_cons,List.foldl_nil]
    rw [show step (moveAddress .rdi .rbx 96 4) s = _ from lea_reg s .rdi .rbx 96 4 live]
    rw [show step (moveAddress .rsi .rbx 192 7) _ = _ from lea_reg _ .rsi .rbx 192 7 (by exact live)]
    rw [twelve _ (by exact live)]
    constructor
    · constructor <;> simp (config := {decide := true}) only [Regs.get_set_ne,BitVec.add_assoc] <;>
        first | rfl | exact live
    · simp (config := {decide := true}) only [Regs.get_set_same,Regs.get_set_ne]
      repeat first | trivial | rfl | constructor

end Crypto.BlsPsi2.X86_64.ADX
