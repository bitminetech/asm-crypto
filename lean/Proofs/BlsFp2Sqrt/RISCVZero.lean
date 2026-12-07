import Proofs.BlsFp2Sqrt.RISCVFlags

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_advance reg_zero memory_put memory_advance pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def zeroLoad : Op := .core (scalar (.load .double 6 29 0#64) 4)
def zeroOr : Op := .core (scalar (.or 5 5 6) 4)
def zeroBody : List Op := [zeroLoad, zeroOr, addImmediate 29 29 8#64 2, addImmediate 7 7 (-1#64) 2]
def zeroBranch : Op := .core (scalar (.branch .ne 7 0 (-12#64)) 4)

theorem zero_image : checkFragment riscvInstructions 156 (zeroBody ++ [zeroBranch]) = true := by decide +kernel

private theorem zero_load_effect (s : CPU) :
    zeroLoad.step s = (s.advance 4).put 6 (s.mem.read64 (s.reg 29)) := by
  change (s.advance 4).put 6 (s.mem.read64 (s.reg 29 + 0#64)) = _
  rw [BitVec.add_zero]

private theorem zero_or_effect (s : CPU) :
    zeroOr.step s = (s.advance 4).put 5 (s.reg 5 ||| s.reg 6) := rfl

structure ZeroStep (s t : CPU) : Prop where
  work : t.reg 29 = s.reg 29 + 8#64
  counter : t.reg 7 = s.reg 7 - 1#64
  accumulated : t.reg 5 = s.reg 5 ||| s.mem.read64 (s.reg 29)
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 12#64

set_option maxRecDepth 12000 in
theorem zero_body_effect (s : CPU) : ZeroStep s (runDecoded zeroBody s) := by
  constructor <;>
    simp (config := {decide := true}) only [zeroBody, runDecoded, List.foldl_cons, List.foldl_nil,
      zero_load_effect, zero_or_effect, step_addi, reg_put, reg_advance, memory_put, memory_advance,
      pc_put, pc_advance, if_pos, if_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

private theorem branch_effect (s : CPU) :
    zeroBranch.step s = if s.reg 7 = 0 then s.advance 4 else { s with pc := s.pc - 12#64 } := by
  change (if s.reg 7 != s.reg 0 then { s with pc := s.pc + (-12#64) } else s.advance 4) = _
  rw [reg_zero]
  by_cases h : s.reg 7 = 0 <;> simp [h, BitVec.sub_eq_add_neg]

def zeroIteration (s : CPU) := zeroBranch.step (runDecoded zeroBody s)

structure ZeroIter (s t : CPU) (n : Nat) : Prop where
  work : t.reg 29 = s.reg 29 + 8#64
  counter : t.reg 7 = BitVec.ofNat 64 n
  accumulated : t.reg 5 = s.reg 5 ||| s.mem.read64 (s.reg 29)
  memory : t.mem = s.mem
  pc : t.pc = if n = 0 then s.pc + 16#64 else s.pc

private theorem loop_edge {s mid : CPU} (effect : ZeroStep s mid) {n : Nat} (fits : n < 6)
    (count : s.reg 7 = BitVec.ofNat 64 (n+1)) : ZeroIter s (zeroBranch.step mid) n := by
  have down : mid.reg 7 = BitVec.ofNat 64 n := by
    rw [effect.counter, count, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact BitVec.add_zero _
  cases n with
  | zero =>
    have z : mid.reg 7 = 0 := down
    have edge := (branch_effect mid).trans (if_pos z)
    rw [edge]
    have pc : (mid.advance 4).pc = s.pc + 16#64 := by
      rw [pc_advance, effect.pc, BitVec.add_assoc]; rfl
    exact ⟨(reg_advance _ _ _).trans effect.work, (reg_advance _ _ _).trans down,
      (reg_advance _ _ _).trans effect.accumulated, (memory_advance _ _).trans effect.memory, pc⟩
  | succ n =>
    have bound := Nat.lt_trans fits (by decide : 6 < 2^64)
    have nz : mid.reg 7 ≠ 0 := by
      intro h
      have v := congrArg BitVec.toNat (down.symm.trans h)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at v
      exact Nat.succ_ne_zero n v
    have edge := (branch_effect mid).trans (if_neg nz)
    rw [edge]
    have pc : mid.pc - 12#64 = s.pc := by rw [effect.pc, BitVec.add_sub_cancel]
    exact ⟨effect.work, down, effect.accumulated, effect.memory, pc.trans (if_neg (Nat.succ_ne_zero n)).symm⟩

theorem zero_iter (s : CPU) {n : Nat} (fits : n < 6) (count : s.reg 7 = BitVec.ofNat 64 (n+1)) :
    ZeroIter s (zeroIteration s) n := loop_edge (zero_body_effect s) fits count

end Crypto.BlsFp2Sqrt.RISCV64
