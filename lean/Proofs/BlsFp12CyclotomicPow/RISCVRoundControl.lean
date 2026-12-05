import Proofs.BlsFp12CyclotomicPow.RISCVControl
import Proofs.BlsFp12CyclotomicPow.RISCVRoundCall

set_option autoImplicit false
set_option maxRecDepth 17000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction Branch reg_put reg_advance)
open Crypto.Baseline

def bitCode : List Op := [shiftWord, maskBit, skipProduct]

theorem bitCheck : checkFragment 0xb4 bitCode = true := by decide +kernel

private theorem bit_reg (s : CPU) (r : Reg) (different : r ≠ 5#5) :
    (execute bitCode s).reg r = s.reg r := by
  let mid := maskBit.step (shiftWord.step s)
  have prior : mid.reg r = s.reg r := by
    by_cases z : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · change (((shiftWord.step s).advance 4).put 5#5 _).reg r = _
      have sh : shiftWord.step s = (s.advance 4).put 5#5
          (s.reg 19#5 >>> ((s.reg 20#5).setWidth 6).toNat) := rfl
      have nz : r ≠ 0 := z
      simp [sh, reg_put, reg_advance, z, different]
  have branch : (skipProduct.step mid).regs = mid.regs := by
    simp only [skipProduct, scalar_step, Instruction.step]
    split <;> rfl
  change (skipProduct.step mid).reg r = _
  unfold CPU.reg at prior ⊢
  rw [branch]
  exact prior

theorem bit_run {base : Addr} (c : Invocation base) (s : CPU) (ready : Running c.cpu s)
    (pc : s.pc = c.cpu.pc + 0xb4#64) (i : Fin 64) (count : s.reg 20#5 = BitVec.ofNat 64 i.val) :
    let out := execute bitCode s
    Path c.cpu s (observations bitCode s) out ∧ Running c.cpu out ∧ out.mem = s.mem ∧ out.reg 20#5 = s.reg 20#5 ∧
      out.pc = c.cpu.pc + (if (exponent c.cpu).getLsbD i.val then 0xc0#64 else 0xca#64) := by
  have executed := fragment_observations bitCheck pc (ready.context.placed c) ⟨rfl, rfl, rfl, trivial⟩
  obtain ⟨dst, counter, word, memory⟩ := bit_test s i count
  let out := execute bitCode s
  have outPC : out.pc = c.cpu.pc + (if (exponent c.cpu).getLsbD i.val then 0xc0#64 else 0xca#64) := by
    change out.pc = _ at dst
    rw [dst, show s.reg 19 = exponent c.cpu from ready.pointers.exponent, pc]
    cases (exponent c.cpu).getLsbD i.val <;> simp [BitVec.add_assoc]
  refine ⟨executed, ⟨ready.context.of_mem_eq memory, ?_⟩, memory, counter, outPC⟩
  exact ⟨(bit_reg s _ (by decide)).trans ready.pointers.dst,
    (bit_reg s _ (by decide)).trans ready.pointers.src,
    (bit_reg s _ (by decide)).trans ready.pointers.exponent,
    (bit_reg s _ (by decide)).trans ready.pointers.sp⟩

def loopLatch (top : Bool) : List Op := [decrement, if top then topExit else repeatRound]
def latchOffset (top : Bool) : Nat := if top then 0xa6 else 0xca
def latchTarget (i : Fin 64) : Addr := if i.val = 0 then 0xd0#64 else 0xac#64

theorem latchCheck (top : Bool) : checkFragment (latchOffset top) (loopLatch top) = true := by
  cases top <;> decide +kernel

private theorem latch_registers (s : CPU) (top : Bool) (r : Reg) (ne : r ≠ 20#5) :
    (execute (loopLatch top) s).reg r = s.reg r := by
  let mid := (s.advance 2).put 20#5 (s.reg 20#5 + (-1#64))
  have after : mid.reg r = s.reg r := by
    by_cases z : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [mid, reg_put, reg_advance, ne, z]
  have shape : execute (loopLatch top) s = (if top then topExit else repeatRound).step mid := rfl
  rw [shape]
  have unchanged : ((if top then topExit else repeatRound).step mid).regs = mid.regs := by
    cases top <;> simp only [if_true, Bool.false_eq_true, if_false, topExit, repeatRound, Op.step] <;> split <;> rfl
  unfold CPU.reg at after ⊢
  rw [unchanged]
  exact after

theorem latch_run {base : Addr} (c : Invocation base) (s : CPU) (ready : Running c.cpu s) (top : Bool)
    (pc : s.pc = c.cpu.pc + BitVec.ofNat 64 (latchOffset top)) (i : Fin 64)
    (count : s.reg 20#5 = BitVec.ofNat 64 i.val) :
    let out := execute (loopLatch top) s
    Path c.cpu s (observations (loopLatch top) s) out ∧ Running c.cpu out ∧ out.mem = s.mem ∧
      out.reg 20#5 = BitVec.ofNat 64 i.val + (-1#64) ∧ out.pc = c.cpu.pc + latchTarget i := by
  have access : DataGrants (loopLatch top) s := by cases top <;> exact ⟨rfl, rfl, trivial⟩
  have execution := fragment_observations (latchCheck top) pc (ready.context.placed c) access
  let out := execute (loopLatch top) s
  have eff : out.pc = c.cpu.pc + latchTarget i ∧ out.reg 20#5 = s.reg 20#5 + (-1#64) ∧ out.mem = s.mem := by
    cases top with
    | false =>
      obtain ⟨finish, reg, memory⟩ := round_latch s i count
      refine ⟨?_, reg, memory⟩
      change out.pc = _ at finish
      rw [finish, pc]
      by_cases z : i.val = 0 <;> simp [z, latchOffset, latchTarget, BitVec.add_assoc] <;> bv_omega
    | true =>
      obtain ⟨finish, reg, memory⟩ := top_latch s i count
      refine ⟨?_, reg, memory⟩
      change out.pc = _ at finish
      rw [finish, pc]
      by_cases z : i.val = 0 <;> simp [z, latchOffset, latchTarget, BitVec.add_assoc]
  refine ⟨execution, ⟨ready.context.of_mem_eq eff.2.2, ?_⟩, eff.2.2, eff.2.1.trans (congrArg (· + (-1#64)) count), eff.1⟩
  exact ⟨(latch_registers s top _ (by decide)).trans ready.pointers.dst,
    (latch_registers s top _ (by decide)).trans ready.pointers.src,
    (latch_registers s top _ (by decide)).trans ready.pointers.exponent,
    (latch_registers s top _ (by decide)).trans ready.pointers.sp⟩

end Crypto.BlsFp12CyclotomicPow.RISCV64
