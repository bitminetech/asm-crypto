import Proofs.BlsPsi.X86ADXCapture

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def affineArgs : List Instr := [moveAddress .rdi .rbp 0 4,moveAddress .rsi .rsp 0 4]

theorem affine_args_code : checkPacket 129 affineArgs = true := by decide +kernel

structure Arguments (s t : Cpu) (bytes : Val) : Prop where
  pc : t.rip = s.rip+bytes
  mem : t.mem = s.mem
  live : t.ms = none
  point : t.regs.get .rbp = s.regs.get .rbp
  result : t.regs.get .rbx = s.regs.get .rbx
  stack : t.regs.get .rsp = s.regs.get .rsp
  mask : t.regs.get .r13 = s.regs.get .r13

set_option maxRecDepth 14000 in
theorem affine_arguments (s : Cpu) (live : s.ms = none) :
    let t := execute affineArgs s
    Arguments s t 8#64 ∧ t.regs.get .rdi = s.regs.get .rbp ∧ t.regs.get .rsi = s.regs.get .rsp := by
  change Arguments s (step (moveAddress .rsi .rsp 0 4) (step (moveAddress .rdi .rbp 0 4) s)) 8#64 ∧
    (step (moveAddress .rsi .rsp 0 4) (step (moveAddress .rdi .rbp 0 4) s)).regs.get .rdi = s.regs.get .rbp ∧
    (step (moveAddress .rsi .rsp 0 4) (step (moveAddress .rdi .rbp 0 4) s)).regs.get .rsi = s.regs.get .rsp
  rw [show step (moveAddress .rdi .rbp 0 4) s = _ from lea_reg s .rdi .rbp 0 4 live]
  rw [show step (moveAddress .rsi .rsp 0 4) _ = _ from lea_reg _ .rsi .rsp 0 4 (by exact live)]
  simp (config := {decide := true}) only [Regs.get_set_ne,Regs.get_set_same,show (0 : Val) = 0#64 from rfl,
    BitVec.add_zero,BitVec.add_assoc]
  exact ⟨⟨rfl,rfl,live,rfl,rfl,rfl,rfl⟩,trivial⟩

end Crypto.BlsPsi.X86_64.ADX
