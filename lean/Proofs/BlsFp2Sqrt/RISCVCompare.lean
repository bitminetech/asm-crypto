import Proofs.BlsFp2Sqrt.RISCVNative
import Proofs.BlsFp2Sqrt.ARMCheckValue

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_zero reg_put reg_advance pc_put pc_advance memory_put memory_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp2Sqrt.ARM64 (diffFold)

def loadDouble (dst src : Reg) : Op := .core (scalar (.load .double dst src 0#64) 2)
private def xorReg (dst lhs rhs : Reg) : Op := .core (scalar (.xor dst lhs rhs) 2)
private def orReg (dst lhs rhs : Reg) : Op := .core (scalar (.or dst lhs rhs) 2)

def compareBody : List Op :=
  [loadDouble 14 11, loadDouble 10 12, xorReg 14 14 10, orReg 15 15 14,
    addImmediate 11 11 8#64 2, addImmediate 12 12 8#64 2, addImmediate 13 13 (-1#64) 2]
def compareBranch : Op := .core (scalar (.branch .ne 13 0 (-14#64)) 2)

theorem compare_image :
    checkFragment riscvInstructions 102 (compareBody ++ [compareBranch]) = true ∧
    checkFragment riscvInstructions 234 (compareBody ++ [compareBranch]) = true := by
  decide +kernel

theorem load_effect (s : CPU) (dst src : Reg) :
    (loadDouble dst src).step s = (s.advance 2).put dst (s.mem.read64 (s.reg src)) := by
  change (s.advance 2).put dst (s.mem.read64 (s.reg src + 0#64)) = _
  rw [BitVec.add_zero]

theorem xor_effect (s : CPU) (dst lhs rhs : Reg) :
    (xorReg dst lhs rhs).step s = (s.advance 2).put dst (s.reg lhs ^^^ s.reg rhs) := rfl

theorem or_effect (s : CPU) (dst lhs rhs : Reg) :
    (orReg dst lhs rhs).step s = (s.advance 2).put dst (s.reg lhs ||| s.reg rhs) := rfl

theorem load_accesses (s : CPU) (dst src : Reg) :
    (loadDouble dst src).accesses s = [.fetch s.pc 2, .read (s.reg src + 0#64) .double] := rfl

theorem xor_accesses (s : CPU) (dst lhs rhs : Reg) :
    (xorReg dst lhs rhs).accesses s = [.fetch s.pc 2] := rfl

theorem or_accesses (s : CPU) (dst lhs rhs : Reg) :
    (orReg dst lhs rhs).accesses s = [.fetch s.pc 2] := rfl

theorem addi_accesses (s : CPU) (dst src : Reg) (imm : Addr) (len : Nat) :
    (addImmediate dst src imm len).accesses s = [.fetch s.pc len] := rfl

structure Compared (s t : CPU) : Prop where
  lhs : t.reg 11#5 = s.reg 11#5 + 8#64
  rhs : t.reg 12#5 = s.reg 12#5 + 8#64
  counter : t.reg 13#5 = s.reg 13#5 + (-1#64)
  difference : t.reg 15#5 = s.reg 15#5 |||
    (s.mem.read64 (s.reg 11#5) ^^^ s.mem.read64 (s.reg 12#5))
  pc : t.pc = s.pc + 14#64
  memory : t.mem = s.mem
  still : ∀ r : Reg, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
    r ≠ 15#5 → t.reg r = s.reg r

set_option maxRecDepth 12000 in
theorem compare_body_effect (s : CPU) : Compared s (runDecoded compareBody s) := by
  constructor
  all_goals
    first | intro r r10 r11 r12 r13 r14 r15; skip | skip
    simp (config := {decide := true}) only [compareBody, runDecoded, List.foldl_cons, List.foldl_nil,
      load_effect, xor_effect, or_effect, step_addi, reg_put, reg_advance,
      pc_put, pc_advance, memory_put, memory_advance, BitVec.add_assoc, if_pos, if_neg, *]
  all_goals first | rfl | by_cases h : r = 0#5 <;> simp [h, *]
  all_goals exact (reg_zero s).symm

private theorem reg_at_pc (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p}).reg r = s.reg r := rfl

private theorem compare_branch_effect (s : CPU) :
    compareBranch.step s =
      if s.reg 13#5 = 0#64 then s.advance 2 else { s with pc := s.pc + (-14#64) } := by
  change (if s.reg 13#5 != s.reg 0#5 then { s with pc := s.pc + (-14#64) } else s.advance 2) = _
  change (if s.reg 13#5 != s.reg 0 then _ else _) = _
  rw [reg_zero]
  by_cases h : s.reg 13#5 = 0#64 <;> simp [h]

def compareIteration (s : CPU) : CPU := compareBranch.step (runDecoded compareBody s)
def comparison (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => compareIteration (comparison s n)

structure CompareIteration (s out : CPU) (n : Nat) : Prop where
  lhs : out.reg 11#5 = s.reg 11#5 + 8#64
  rhs : out.reg 12#5 = s.reg 12#5 + 8#64
  counter : out.reg 13#5 = BitVec.ofNat 64 n
  difference : out.reg 15#5 = s.reg 15#5 |||
    (s.mem.read64 (s.reg 11#5) ^^^ s.mem.read64 (s.reg 12#5))
  memory : out.mem = s.mem
  pc : out.pc = if n = 0 then s.pc + 16#64 else s.pc

private theorem for_fallthrough {s mid : CPU}
    (effect : Compared s mid) (count : mid.reg 13#5 = 0#64) :
    CompareIteration s (mid.advance 2) 0 := by
  have pc : (mid.advance 2).pc = s.pc + 16#64 := by
    rw [pc_advance, effect.pc, BitVec.add_assoc]
    rfl
  exact ⟨(reg_advance _ _ _).trans effect.lhs, (reg_advance _ _ _).trans effect.rhs,
    (reg_advance _ _ _).trans count, (reg_advance _ _ _).trans effect.difference,
    (memory_advance _ _).trans effect.memory, pc⟩

private theorem for_backedge {s mid : CPU} {n : Nat}
    (effect : Compared s mid) (count : mid.reg 13#5 = BitVec.ofNat 64 n.succ) :
    CompareIteration s { mid with pc := mid.pc + (-14#64) } n.succ := by
  have pc : mid.pc + (-14#64) = s.pc := by
    rw [effect.pc, BitVec.add_assoc]
    exact BitVec.add_zero _
  exact ⟨(reg_at_pc _ _ _).trans effect.lhs, (reg_at_pc _ _ _).trans effect.rhs,
    (reg_at_pc _ _ _).trans count, (reg_at_pc _ _ _).trans effect.difference, effect.memory,
    pc.trans (if_neg (Nat.succ_ne_zero n)).symm⟩

private theorem succ_word_nonzero (n : Nat) (small : n.succ < 6) : BitVec.ofNat 64 n.succ ≠ 0#64 := by
  have bound : n.succ < 2^64 := Nat.lt_trans small (by decide)
  intro h
  have value := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at value
  exact Nat.succ_ne_zero n value

private theorem compare_latch {s mid : CPU} (effect : Compared s mid) (n : Nat)
    (count : s.reg 13#5 = BitVec.ofNat 64 (n+1)) (small : n < 6) :
    CompareIteration s (compareBranch.step mid) n := by
  have decremented : mid.reg 13#5 = BitVec.ofNat 64 n := by
    rw [effect.counter, count, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  cases n with
  | zero =>
    have zero : mid.reg 13#5 = 0#64 := decremented
    have fall : compareBranch.step mid = mid.advance 2 :=
      (compare_branch_effect mid).trans (if_pos zero)
    exact fall.symm ▸ for_fallthrough effect zero
  | succ n =>
    have nz : mid.reg 13#5 ≠ 0#64 := fun h => succ_word_nonzero n small (decremented.symm.trans h)
    have back : compareBranch.step mid = { mid with pc := mid.pc + (-14#64) } :=
      (compare_branch_effect mid).trans (if_neg nz)
    exact back.symm ▸ for_backedge effect decremented

theorem compare_iteration {s : CPU} (n : Nat) (count : s.reg 13#5 = BitVec.ofNat 64 (n+1))
    (small : n < 6) :
    CompareIteration s (compareIteration s) n :=
  compare_latch (compare_body_effect s) n count small

end Crypto.BlsFp2Sqrt.RISCV64
