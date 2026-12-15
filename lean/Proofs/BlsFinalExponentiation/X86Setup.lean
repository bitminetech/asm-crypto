import Proofs.BlsFinalExponentiation.X86Return

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (pushedMemory move_reg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFpMul.X86_64 (mov)

def setup (s : Cpu) := execute setupCode (guarded s)
def small (s : Cpu) := execute smallCode (guarded s)

theorem setup_eq : setupCode =
    [mov .rbx .rdx, mov .rbp .rdi, ⟨.lea .q .r12 (fromReg .rsi 8), 4⟩,
      ⟨.lea .q .r13 {ripRel := true,disp := BitVec.ofInt 64 (x86ExponentDelta - x86ExponentOffset - 7)}, 7⟩] := rfl

theorem small_eq : smallCode = [⟨.mov .d (.reg .rax) (.imm 1), 5⟩, ⟨.jmp (.rel 428), 5⟩] := rfl

theorem setup_trace (s : Cpu) (live : s.ms = none) :
    observations setupCode s = [(s.rip,setupCode[0]!,[]),(s.rip + 3#64,setupCode[1]!,[]),
      (s.rip + 6#64,setupCode[2]!,[]),(s.rip + 10#64,setupCode[3]!,[])] := by
  simp only [setup_eq,observations,mov]
  rw [move_reg _ _ _ _ live,move_reg _ _ _ _ (by exact live),lea_reg _ _ _ _ _ (by exact live)]
  simp only [BitVec.add_assoc]
  rfl

theorem small_trace (s : Cpu) (live : s.ms = none) :
    observations smallCode s = [(s.rip,smallCode[0]!,[]),(s.rip + 5#64,smallCode[1]!,[])] := by
  simp only [small_eq,observations]
  rw [step_mov_reg_imm _ _ _ live]
  rfl

variable [FeatureProfile] {base : Val}

structure Captured (c : Invocation base) (t : Cpu) : Prop where
  pc : t.rip = c.cpu.rip + 52#64
  live : t.ms = none
  stack : t.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  mem : t.mem = pushedMemory c.cpu 6
  pointers : Pointers c.layout t

theorem setup_effect (c : Invocation base) (fit : needed ≤ c.size) : Captured c (setup c.cpu) := by
  have h := c.guard
  have pc : (guarded c.cpu).rip = c.cpu.rip + 35#64 := by rw [h.pc,if_pos fit]
  simp only [setup,setup_eq,execute,List.foldl_cons,List.foldl_nil,mov]
  rw [move_reg _ _ _ _ h.live,move_reg _ _ _ _ (by exact h.live),lea_reg _ _ _ _ _ (by exact h.live),
    step_lea _ _ _ (by exact h.live) rfl]
  refine ⟨?_,h.live,?_,h.memory,?_,?_,?_,?_⟩
  all_goals
    simp (config := {decide := true}) only [Value.writeView_q,Regs.get_set_same,Regs.get_set_ne,pc,h.stack,
      h.dst,h.input,h.work,Ea.offset,if_true,BitVec.add_assoc]
    <;> rfl

structure Short (c : Invocation base) (t : Cpu) : Prop where
  pc : t.rip = c.cpu.rip + 463#64
  live : t.ms = none
  stack : t.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  mem : t.mem = pushedMemory c.cpu 6
  status : t.regs.get .rax = 1#64

theorem small_effect (c : Invocation base) (short : c.size < needed) : Short c (small c.cpu) := by
  have h := c.guard
  have pc : (guarded c.cpu).rip = c.cpu.rip + 25#64 := by rw [h.pc,if_neg (not_le.mpr short)]
  simp only [small,small_eq,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm _ _ _ h.live,step_jmp_rel _ (by exact h.live) (by
    change canonical ((guarded c.cpu).rip + 5#64 + 5#64 + 428#64) = true
    rw [pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    exact c.wrapper 463 (by decide))]
  refine ⟨?_,h.live,?_,h.memory,?_⟩
  · simp only [pc,BitVec.add_assoc]; rfl
  · exact h.stack
  · rfl

theorem setup_run (c : Invocation base) (fit : needed ≤ c.size) :
    LinkedReplay (wrapperFamily c.cpu.rip) c.authority (guarded c.cpu)
      (observations setupCode (guarded c.cpu)) (setup c.cpu) := by
  refine replay_exact (scalar_ready (off := 35) (ops := setupCode) (fragments hasADX).2.2.1
    (by rw [c.guard.pc,if_pos fit]) ?_ (setup_effect c fit).live)
    (LinkedReplay.placed (guard_run c) c.placed)
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem small_run (c : Invocation base) (short : c.size < needed) :
    LinkedReplay (wrapperFamily c.cpu.rip) c.authority (guarded c.cpu)
      (observations smallCode (guarded c.cpu)) (small c.cpu) := by
  refine replay_exact (scalar_ready (off := 25) (ops := smallCode) (fragments hasADX).2.1
    (by rw [c.guard.pc,if_neg (not_le.mpr short)]) ?_ (small_effect c short).live)
    (LinkedReplay.placed (guard_run c) c.placed)
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

end Crypto.BlsFinalExponentiation.X86_64
