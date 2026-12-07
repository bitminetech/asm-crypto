import Proofs.BlsPsi2.RISCVNormalize

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_advance)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG1Double (later_read)
open Crypto.Baseline

def normalStep (s : CPU) := normalizeBranch.step (runDecoded normalPrefix s)
def zeroStep (s : CPU) := zeroBranch.step (runDecoded zeroPrefix s)

def normalMany (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => normalStep (normalMany s n)

def clearMany (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => zeroStep (clearMany s n)

structure NormalIteration (s t : CPU) (left : Nat) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 13) (s.mem.read64 (s.reg 14) &&& s.reg 15)
  dst : t.reg 13 = s.reg 13+8#64
  src : t.reg 14 = s.reg 14+8#64
  count : t.reg 12 = BitVec.ofNat 64 left
  mask : t.reg 15 = s.reg 15
  point : t.reg 9 = s.reg 9
  stack : t.reg 2 = s.reg 2
  pc : t.pc = if left = 0 then s.pc+14#64 else s.pc

structure ZeroIteration (s t : CPU) (left : Nat) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 13) 0#64
  dst : t.reg 13 = s.reg 13+8#64
  count : t.reg 12 = BitVec.ofNat 64 left
  value : t.reg 10 = 0#64
  point : t.reg 9 = s.reg 9
  stack : t.reg 2 = s.reg 2
  pc : t.pc = if left = 0 then s.pc+8#64 else s.pc

private theorem decrement_count {left : Nat} {before after : Addr} (h : after = before-1#64)
    (count : before = BitVec.ofNat 64 (left+1)) :
    after = BitVec.ofNat 64 left := by
  rw [h,count,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem counter_nonzero {left : Nat} (fits : left < 6) (nonzero : left ≠ 0)
    {reg : Addr} (count : reg = BitVec.ofNat 64 left) : reg ≠ 0 := by
  intro h
  have eq := congrArg BitVec.toNat (count.symm.trans h)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : left < 2^64)] at eq
  exact nonzero eq

private theorem normal_end {s mid : CPU} (p : NormalWord s mid) {left : Nat} (fits : left < 6)
    (count : mid.reg 12 = BitVec.ofNat 64 left) : NormalIteration s (normalizeBranch.step mid) left := by
  rw [normalize_branch]
  by_cases last : left = 0
  · subst left
    rw [if_pos (show mid.reg 12 = 0 from count)]
    exact ⟨(Crypto.RISCV64.memory_advance _ _).trans p.memory,(reg_advance _ _ _).trans p.dst,
      (reg_advance _ _ _).trans p.src,(reg_advance _ _ _).trans count,(reg_advance _ _ _).trans p.mask,
      (reg_advance _ _ _).trans p.point,(reg_advance _ _ _).trans p.stack,
      by rw [Crypto.RISCV64.pc_advance,p.pc,BitVec.add_assoc]; rfl⟩
  · rw [if_neg (counter_nonzero fits last count)]
    exact ⟨p.memory,p.dst,p.src,count,p.mask,p.point,p.stack,
      by rw [if_neg last]; change mid.pc-12#64 = _; rw [p.pc,BitVec.add_sub_cancel]⟩

private theorem zero_end {s mid : CPU} (p : ZeroWord s mid) {left : Nat} (fits : left < 6)
    (count : mid.reg 12 = BitVec.ofNat 64 left) : ZeroIteration s (zeroBranch.step mid) left := by
  rw [zero_branch]
  by_cases last : left = 0
  · subst left
    rw [if_pos (show mid.reg 12 = 0 from count)]
    exact ⟨(Crypto.RISCV64.memory_advance _ _).trans p.memory,(reg_advance _ _ _).trans p.dst,
      (reg_advance _ _ _).trans count,(reg_advance _ _ _).trans p.value,
      (reg_advance _ _ _).trans p.point,(reg_advance _ _ _).trans p.stack,
      by rw [Crypto.RISCV64.pc_advance,p.pc,BitVec.add_assoc]; rfl⟩
  · rw [if_neg (counter_nonzero fits last count)]
    exact ⟨p.memory,p.dst,count,p.value,p.point,p.stack,
      by rw [if_neg last]; change mid.pc-6#64 = _; rw [p.pc,BitVec.add_sub_cancel]⟩

attribute [local irreducible] runDecoded in
theorem normalization_step (s : CPU) {left : Nat} (fits : left < 6)
    (count : s.reg 12 = BitVec.ofNat 64 (left+1)) : NormalIteration s (normalStep s) left :=
  let p := normal_prefix s
  normal_end p fits (decrement_count p.count count)

attribute [local irreducible] runDecoded in
theorem clearing_step (s : CPU) {left : Nat} (fits : left < 6)
    (zero : s.reg 10 = 0#64) (count : s.reg 12 = BitVec.ofNat 64 (left+1)) :
    ZeroIteration s (zeroStep s) left :=
  let p := zero_prefix s zero
  zero_end p fits (decrement_count p.count count)

structure Normalized (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = writeWords s.mem (s.reg 13)
    (fun i => s.mem.read64 (s.reg 14+BitVec.ofNat 64 (8 * i)) &&& s.reg 15) n
  dst : t.reg 13 = s.reg 13+BitVec.ofNat 64 (8*n)
  src : t.reg 14 = s.reg 14+BitVec.ofNat 64 (8*n)
  count : t.reg 12 = BitVec.ofNat 64 (6-n)
  mask : t.reg 15 = s.reg 15
  point : t.reg 9 = s.reg 9
  stack : t.reg 2 = s.reg 2
  pc : t.pc = if n = 6 then s.pc+14#64 else s.pc

structure Cleared (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = writeWords s.mem (s.reg 13) (fun _ => 0#64) n
  dst : t.reg 13 = s.reg 13+BitVec.ofNat 64 (8*n)
  count : t.reg 12 = BitVec.ofNat 64 (6-n)
  value : t.reg 10 = 0#64
  point : t.reg 9 = s.reg 9
  stack : t.reg 2 = s.reg 2
  pc : t.pc = if n = 6 then s.pc+8#64 else s.pc

attribute [local irreducible] normalMany in
theorem normalized_many (s : CPU) (dst : (copiedRegion (s.reg 13) 6).Valid)
    (src : (copiedRegion (s.reg 14) 6).Valid)
    (apart : (copiedRegion (s.reg 13) 6).Disjoint (copiedRegion (s.reg 14) 6))
    (count : s.reg 12 = 6#64) (n : Nat) (fits : n ≤ 6) : Normalized s (normalMany s n) n := by
  induction n with
  | zero => rw [normalMany]; exact ⟨rfl,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm,
      count,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    let t := normalMany s n
    have old : Normalized s t n := ih (by omega)
    have next : t.reg 12 = BitVec.ofNat 64 (6-(n+1)+1) := by rw [old.count,show 6-n = 6-(n+1)+1 by omega]
    have p := normalization_step t (by omega : 6-(n+1) < 6) next
    rw [normalMany]
    refine ⟨?_,?_,?_,p.count,p.mask.trans old.mask,p.point.trans old.point,p.stack.trans old.stack,?_⟩
    · rw [p.memory,old.dst,old.src,old.mask,old.memory,later_read _ _ _ _ _ _ _ dst src (.inr apart) (by omega) (by omega)]
      rfl
    · rw [p.dst,old.dst,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [p.src,old.src,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [p.pc,old.pc,if_neg (by omega : n ≠ 6)]
      by_cases done : n+1 = 6
      · rw [if_pos done,if_pos (by omega : 6-(n+1) = 0)]
      · rw [if_neg done,if_neg (by omega : 6-(n+1) ≠ 0)]

attribute [local irreducible] clearMany in
theorem cleared_many (s : CPU) (zero : s.reg 10 = 0#64)
    (count : s.reg 12 = 6#64) (n : Nat) (fits : n ≤ 6) : Cleared s (clearMany s n) n := by
  induction n with
  | zero => rw [clearMany]; exact ⟨rfl,(BitVec.add_zero _).symm,count,zero,rfl,rfl,rfl⟩
  | succ n ih =>
    let t := clearMany s n
    have old : Cleared s t n := ih (by omega)
    have next : t.reg 12 = BitVec.ofNat 64 (6-(n+1)+1) := by rw [old.count,show 6-n = 6-(n+1)+1 by omega]
    have p := clearing_step t (by omega : 6-(n+1) < 6) old.value next
    rw [clearMany]
    refine ⟨?_,?_,p.count,p.value,p.point.trans old.point,p.stack.trans old.stack,?_⟩
    · rw [p.memory,old.dst,old.memory]
      rfl
    · rw [p.dst,old.dst,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [p.pc,old.pc,if_neg (by omega : n ≠ 6)]
      by_cases done : n+1 = 6
      · rw [if_pos done,if_pos (by omega : 6-(n+1) = 0)]
      · rw [if_neg done,if_neg (by omega : 6-(n+1) ≠ 0)]

end Crypto.BlsPsi2.RISCV64
