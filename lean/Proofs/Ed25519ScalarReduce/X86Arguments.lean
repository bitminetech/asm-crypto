import Proofs.Ed25519ScalarReduce.X86Code

namespace Crypto.Ed25519.ScalarReduce.X86_64

open X86
open Crypto.Poly1305.X86_64 (step_mov)

structure ArgumentView (s out : Cpu) (a b c d : Val) : Prop where
  first : out.regs.get .rdi = a
  second : out.regs.get .rsi = b
  third : out.regs.get .rdx = c
  fourth : out.regs.get .rcx = d
  resultPointer : out.regs.get .rbx = s.regs.get .rbx
  modulusPointer : out.regs.get .rbp = s.regs.get .rbp
  stack : out.regs.get .rsp = s.regs.get .rsp
  memory : out.mem = s.mem
  live : out.ms = none

theorem mulLower_arguments (s : Cpu) (live : s.ms = none) :
    ArgumentView s (run mulLowerArgs s) (s.regs.get .rsp) (s.regs.get .rbp + 72)
      (s.regs.get .rbp) (s.regs.get .rsp + 64) := by
  simp only [mulLowerArgs, move, addr, run, List.foldl_cons, List.foldl_nil]
  rw [step_mov _ (.reg .rdi) (.reg .rsp) _ live rfl rfl]
  rw [step_lea .q .rsi _ (by exact live) rfl]
  rw [step_mov _ (.reg .rdx) (.reg .rbp) _ (by exact live) rfl rfl]
  rw [step_lea .q .rcx _ (by exact live) rfl]
  constructor <;>
    simp (config := {decide := true}) [live,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Value.writeView_q, Value.trunc_q, Ea.offset, Regs.get_set_ne, Regs.get_set_same]

theorem mulUpper_arguments (s : Cpu) (live : s.ms = none) :
    ArgumentView s (run mulUpperArgs s) (s.regs.get .rsp + 32) (s.regs.get .rbp + 104)
      (s.regs.get .rbp) (s.regs.get .rsp + 96) := by
  simp only [mulUpperArgs, move, addr, run, List.foldl_cons, List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl]
  rw [step_lea .q .rsi _ (by exact live) rfl]
  rw [step_mov _ (.reg .rdx) (.reg .rbp) _ (by exact live) rfl rfl]
  rw [step_lea .q .rcx _ (by exact live) rfl]
  constructor <;>
    simp (config := {decide := true}) [live,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Value.writeView_q, Value.trunc_q, Ea.offset, Regs.get_set_ne, Regs.get_set_same]

theorem add_arguments (s : Cpu) (live : s.ms = none) :
    ArgumentView s (run addArgs s) (s.regs.get .rsp) (s.regs.get .rsp + 64)
      (s.regs.get .rsp + 96) (s.regs.get .rbp) := by
  simp only [addArgs, move, addr, run, List.foldl_cons, List.foldl_nil]
  rw [step_mov _ (.reg .rdi) (.reg .rsp) _ live rfl rfl]
  rw [step_lea .q .rsi _ (by exact live) rfl]
  rw [step_lea .q .rdx _ (by exact live) rfl]
  rw [step_mov _ (.reg .rcx) (.reg .rbp) _ (by exact live) rfl rfl]
  constructor <;>
    simp (config := {decide := true}) [live,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Value.writeView_q, Value.trunc_q, Ea.offset, Regs.get_set_ne, Regs.get_set_same]

end Crypto.Ed25519.ScalarReduce.X86_64
