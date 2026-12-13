import Proofs.BlsPsi.RISCVRealCopyReplay
import Proofs.BlsPsi2.RISCVSetup

set_option maxRecDepth 18000

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_zero reg_advance reg_write pc_put pc_advance pc_write memory_advance memory_put memory_write)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsPsi2.RISCVScalar (addImmediate step_addi)
open Crypto.BlsPsi2.RISCV64 (addressUpper upper_effect loadImmediate immediate_effect)
open Crypto.HMACSHA256.ARM64 (writeWords)

def oneArguments : List Op :=
  [addressUpper 29 28672#64,addImmediate 29 29 (-1684#64) 4,addImmediate 29 29 56#64 4,
    addImmediate 30 2 192#64 4,loadImmediate 7 6]

def zeroArguments : List Op := [addImmediate 30 2 240#64 4,loadImmediate 7 6]

def storeZero : Op := .core (scalar (.store .double 0 30 0) 4)
def zeroPrefix : List Op := [storeZero,addImmediate 30 30 8 2,addImmediate 7 7 (-1#64) 2]
def zeroBranch : Op := .core (scalar (.branch .ne 7 0 (-8#64)) 4)
def zeroLoop : List Op := zeroPrefix ++ [zeroBranch]

theorem one_arguments_checked : checkFragment riscvInstructions 172 oneArguments = true := by decide +kernel
theorem zero_arguments_checked : checkFragment riscvInstructions 208 zeroArguments = true := by decide +kernel
theorem zero_loop_checked : checkFragment riscvInstructions 214 zeroLoop = true := by decide +kernel

theorem one_arguments (s : CPU) :
    let t := runDecoded oneArguments s
    t.reg 29 = s.pc+27044#64 ∧ t.reg 30 = s.reg 2+192#64 ∧ t.reg 7 = 6#64 ∧
      t.pc = s.pc+18#64 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 := by
  simp (config := {decide := true}) only [oneArguments,runDecoded,List.foldl_cons,List.foldl_nil,
    upper_effect,step_addi,immediate_effect,reg_put,reg_advance,pc_put,pc_advance,if_pos,if_neg,BitVec.add_assoc]
  repeat constructor <;> first | rfl | trivial

theorem zero_arguments (s : CPU) :
    let t := runDecoded zeroArguments s
    t.reg 30 = s.reg 2+240#64 ∧ t.reg 7 = 6#64 ∧
      t.pc = s.pc+6#64 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 := by
  simp (config := {decide := true}) only [zeroArguments,runDecoded,List.foldl_cons,List.foldl_nil,
    step_addi,immediate_effect,reg_put,reg_advance,pc_put,pc_advance,if_pos,if_neg,BitVec.add_assoc]
  repeat constructor <;> first | rfl | trivial

def zeroStep (s : CPU) := zeroBranch.step (runDecoded zeroPrefix s)
def clearMany (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => zeroStep (clearMany s n)

structure ZeroWord (s t : CPU) : Prop where
  mem : t.mem = s.mem.write64 (s.reg 30) 0#64
  dst : t.reg 30 = s.reg 30 + 8#64
  count : t.reg 7 = s.reg 7 - 1#64
  pc : t.pc = s.pc+8#64
  stable : ∀ r, r ≠ 7 → r ≠ 30 → t.reg r = s.reg r

private theorem store_zero (s : CPU) : storeZero.step s = (s.advance 4).write (s.mem.write64 (s.reg 30) 0#64) := by
  change (s.advance 4).write (s.mem.write64 (s.reg 30+0#64) (s.reg 0)) = _
  rw [BitVec.add_zero,reg_zero]
  rfl

theorem zero_prefix (s : CPU) : ZeroWord s (runDecoded zeroPrefix s) := by
  simp only [zeroPrefix,runDecoded,List.foldl_cons,List.foldl_nil,store_zero,step_addi]
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) only [reg_put,reg_advance,reg_write,if_neg,if_pos]
    rfl
  · simp (config := {decide := true}) only [reg_put,reg_advance,reg_write,if_neg,if_pos,BitVec.sub_eq_add_neg]
  · simp only [pc_put,pc_advance,pc_write,BitVec.add_assoc]
    rfl
  · intro r first second
    by_cases z : r = 0
    · subst r; simp only [reg_zero]
    · exact by simp only [reg_put,reg_advance,reg_write,if_neg z,if_neg first,if_neg second]

private theorem zero_branch (s : CPU) :
    zeroBranch.step s = if s.reg 7 = 0 then s.advance 4 else {s with pc := s.pc-8#64} := by
  unfold zeroBranch
  change (if s.reg 7 != s.reg 0 then {s with pc := s.pc + (-8#64)} else s.advance 4) = _
  rw [reg_zero]
  by_cases h : s.reg 7 = 0 <;> simp [h,BitVec.sub_eq_add_neg]

structure ZeroIteration (s t : CPU) (left : Nat) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 30) 0#64
  dst : t.reg 30 = s.reg 30+8#64
  count : t.reg 7 = BitVec.ofNat 64 left
  pc : t.pc = if left = 0 then s.pc+12#64 else s.pc
  stable : ∀ r, r ≠ 7 → r ≠ 30 → t.reg r = s.reg r

attribute [local irreducible] runDecoded in
theorem clearing_step (s : CPU) {left : Nat} (fits : left < 6)
    (count : s.reg 7 = BitVec.ofNat 64 (left+1)) : ZeroIteration s (zeroStep s) left := by
  let mid := runDecoded zeroPrefix s
  have w : ZeroWord s mid := zero_prefix s
  have down : mid.reg 7 = BitVec.ofNat 64 left := by
    rw [w.count,count,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact BitVec.add_zero _
  change ZeroIteration s (zeroBranch.step mid) left
  rw [zero_branch]
  by_cases done : left = 0
  · subst left
    rw [if_pos (show mid.reg 7 = 0 from down)]
    refine ⟨w.mem,w.dst,down,?_,w.stable⟩
    rw [pc_advance,w.pc,BitVec.add_assoc]
    rfl
  · have live : mid.reg 7 ≠ 0 := by
      intro h
      have same := congrArg BitVec.toNat (down.symm.trans h)
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : left < 2^64)] at same
      exact done same
    rw [if_neg live]
    refine ⟨w.mem,w.dst,down,?_,w.stable⟩
    rw [if_neg done]
    change mid.pc-8#64 = s.pc
    rw [w.pc,BitVec.add_sub_cancel]

structure Cleared (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = writeWords s.mem (s.reg 30) (fun _ => 0#64) n
  dst : t.reg 30 = s.reg 30+BitVec.ofNat 64 (8*n)
  count : t.reg 7 = BitVec.ofNat 64 (6-n)
  pc : t.pc = if n = 6 then s.pc+12#64 else s.pc
  stable : ∀ r, r ≠ 7 → r ≠ 30 → t.reg r = s.reg r

attribute [local irreducible] clearMany in
theorem cleared_many (s : CPU) (count : s.reg 7 = 6#64) (n : Nat) (fits : n ≤ 6) :
    Cleared s (clearMany s n) n := by
  induction n with
  | zero => rw [clearMany]; exact ⟨rfl,(BitVec.add_zero _).symm,count,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    let t := clearMany s n
    have old : Cleared s t n := ih (by omega)
    have next : t.reg 7 = BitVec.ofNat 64 (6-(n+1)+1) := by rw [old.count,show 6-n = 6-(n+1)+1 by omega]
    have p := clearing_step t (by omega : 6-(n+1) < 6) next
    rw [clearMany]
    refine ⟨?_,?_,p.count,?_,fun r a b => (p.stable r a b).trans (old.stable r a b)⟩
    · rw [p.memory,old.dst,old.memory]
      rfl
    · rw [p.dst,old.dst,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [p.pc,old.pc,if_neg (by omega : n ≠ 6)]
      by_cases done : n+1 = 6
      · rw [if_pos done,if_pos (by omega : 6-(n+1) = 0)]
      · rw [if_neg done,if_neg (by omega : 6-(n+1) ≠ 0)]

end Crypto.BlsPsi.RISCV64
