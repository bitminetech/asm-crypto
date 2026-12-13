import Proofs.BlsPsi2.X86ADXSetup

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsPsi2.X86Memory (lea_reg)
open Crypto.BlsFpMul.X86_64 (mov)
open Crypto.HMACSHA256.X86_64 (move_reg returnCode)

def ripAddress (dst : GPR) (off : Val) : Instr :=
  ⟨.lea .q dst ({ ripRel := true, disp := off, ripWf := by decide } : Ea),7⟩

def scanLimit : Instr := ⟨.mov .d (.reg .rcx) (.imm 12#64),5⟩
def affineArgs : List Instr := [moveAddress .rdi .rbx 0 3,moveAddress .rsi .rsp 0 4]
def scaleArgs : List Instr :=
  [moveAddress .rdi .rsp 0 4,ripAddress .rsi 41843#64,moveAddress .rdx .rbx 192 7]
def negArgs : List Instr := [moveAddress .rdi .rsp 96 5,moveAddress .rsi .rbx 192 7]
def selectArgs (y : Bool) : List Instr :=
  [if y then moveAddress .rdi .rbx 96 4 else mov .rdi .rbx,
    moveAddress .rsi .rbx 192 7,scanLimit]
def normalizeArgs : List Instr := [ripAddress .rcx 40772#64,moveAddress .rdx .rbx 192 7]
def zeroArgs : List Instr := [moveAddress .rcx .rbx 240 7,clearLo .rax]
def leave : List Instr := returnCode 200#64 7

theorem affine_args_code : checkPacket 126 affineArgs = true := by decide +kernel
theorem scale_args_code : checkPacket 138 scaleArgs = true := by decide +kernel
theorem neg_args_code : checkPacket 206 negArgs = true := by decide +kernel
theorem select_args_code : checkPacket 161 (selectArgs false) = true ∧
    checkPacket 223 (selectArgs true) = true := by decide +kernel
theorem normalize_args_code : checkPacket 269 normalizeArgs = true := by decide +kernel
theorem zero_args_code : checkPacket 347 zeroArgs = true := by decide +kernel
theorem leave_code : checkPacket 400 leave = true := by decide +kernel

structure Arguments (s t : Cpu) (bytes : Val) : Prop where
  pc : t.rip = s.rip+bytes
  mem : t.mem = s.mem
  live : t.ms = none
  point : t.regs.get .rbx = s.regs.get .rbx
  stack : t.regs.get .rsp = s.regs.get .rsp
  mask : t.regs.get .r12 = s.regs.get .r12

set_option maxRecDepth 14000 in
theorem affine_arguments (s : Cpu) (live : s.ms = none) :
    let t := execute affineArgs s
    Arguments s t 7#64 ∧ t.regs.get .rdi = s.regs.get .rbx ∧ t.regs.get .rsi = s.regs.get .rsp := by
  change Arguments s (step (moveAddress .rsi .rsp 0 4) (step (moveAddress .rdi .rbx 0 3) s)) 7#64 ∧
    (step (moveAddress .rsi .rsp 0 4) (step (moveAddress .rdi .rbx 0 3) s)).regs.get .rdi = s.regs.get .rbx ∧
    (step (moveAddress .rsi .rsp 0 4) (step (moveAddress .rdi .rbx 0 3) s)).regs.get .rsi = s.regs.get .rsp
  rw [show step (moveAddress .rdi .rbx 0 3) s = _ from lea_reg s .rdi .rbx 0 3 live]
  rw [show step (moveAddress .rsi .rsp 0 4) _ = _ from lea_reg _ .rsi .rsp 0 4 (by exact live)]
  simp (config := {decide := true}) only [Regs.get_set_ne,Regs.get_set_same,show (0 : Val) = 0#64 from rfl,
    BitVec.add_zero,BitVec.add_assoc]
  exact ⟨⟨rfl,rfl,live,rfl,rfl,rfl⟩,trivial⟩

set_option maxRecDepth 14000 in
theorem neg_arguments (s : Cpu) (live : s.ms = none) :
    let t := execute negArgs s
    Arguments s t 12#64 ∧ t.regs.get .rsi = s.regs.get .rbx+192#64 ∧
      t.regs.get .rdi = s.regs.get .rsp+96#64 := by
  change Arguments s (step (moveAddress .rsi .rbx 192 7) (step (moveAddress .rdi .rsp 96 5) s)) 12#64 ∧
    (step (moveAddress .rsi .rbx 192 7) (step (moveAddress .rdi .rsp 96 5) s)).regs.get .rsi = s.regs.get .rbx+192#64 ∧
    (step (moveAddress .rsi .rbx 192 7) (step (moveAddress .rdi .rsp 96 5) s)).regs.get .rdi = s.regs.get .rsp+96#64
  rw [show step (moveAddress .rdi .rsp 96 5) s = _ from lea_reg s .rdi .rsp 96 5 live]
  rw [show step (moveAddress .rsi .rbx 192 7) _ = _ from lea_reg _ .rsi .rbx 192 7 (by exact live)]
  simp (config := {decide := true}) only [Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]
  exact ⟨⟨rfl,rfl,live,rfl,rfl,rfl⟩,rfl,rfl⟩

end Crypto.BlsPsi2.X86_64.ADX
