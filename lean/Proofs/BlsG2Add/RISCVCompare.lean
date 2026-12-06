import Proofs.BlsG2Add.RISCVSelectCode
import Proofs.BlsFp6Mul.ARMWordValue
import Proofs.BlsFp6Mul.ARMAddSub

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_zero reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (Op execute scalar execute_append)
open Crypto.BlsG2Double.RISCV64 (loop)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)

private def xorWords (a b : Words) : Words :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3, a.w4 ^^^ b.w4, a.w5 ^^^ b.w5⟩

private theorem equality_reduce (a b : Words) :
    ((xorWords a b).orReduce == 0) = (a.value == b.value) := by
  have xorZero (x y : Addr) : x ^^^ y = 0 ↔ x = y := BitVec.xor_eq_zero_iff
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  simp only [xorWords, Words.orReduce, BitVec.or_eq_zero_iff, xorZero]
  constructor
  · intro all
    cases a
    cases b
    simp_all
  · intro same
    rw [Crypto.BlsFp6Mul.ARM64.words_injective _ _ same]
    simp

def compareOr (s : CPU) : Nat → Addr
  | 0 => s.reg 5#5
  | n+1 => compareOr s n |||
    (s.mem.read64 (s.reg 29#5 + BitVec.ofNat 64 (8 * n)) ^^^ s.mem.read64 (s.reg 30#5 + BitVec.ofNat 64 (8 * n)))

structure Comparison (s t : CPU) (n : Nat) : Prop where
  mem : t.mem = s.mem
  accumulated : t.reg 5#5 = compareOr s n
  left : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8 * n)
  right : t.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8 * n)
  count : t.reg 7#5 = s.reg 7#5 - BitVec.ofNat 64 n
  pc : t.pc = if n = 12 then s.pc+26#64 else s.pc

private theorem counter_step (w : Addr) : w + (-1#64) = 0#64 ↔ w = 1#64 := by
  rw [← BitVec.sub_eq_add_neg]
  bv_omega

private theorem compareBody_effect (s : CPU) :
    let t := execute (compareCycle.take 7) s
    t.mem = s.mem ∧ t.reg 5#5 = s.reg 5#5 ||| (s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 30#5)) ∧
    t.reg 29#5 = s.reg 29#5+8#64 ∧ t.reg 30#5 = s.reg 30#5+8#64 ∧ t.reg 7#5 = s.reg 7#5-1#64 ∧ t.pc = s.pc+22#64 := by
  simp [compareCycle,readQ,imm,scalar,execute,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load,reg_put,reg_advance,pc_put,pc_advance,BitVec.add_assoc,BitVec.sub_eq_add_neg]

private theorem compare_back (s : CPU) :
    execute [scalar (.branch .ne 7 0 (-22#64)) 4] s =
      if s.reg 7#5 = 0#64 then s.advance 4 else {s with pc := s.pc-22#64} := by
  simp [scalar,execute,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,show s.reg 0#5 = 0#64 from reg_zero s,BitVec.sub_eq_add_neg]

attribute [local irreducible] execute

private theorem compared_parts (s mid : CPU)
    (frame : mid.mem = s.mem ∧ mid.reg 5#5 = s.reg 5#5 |||
      (s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 30#5)) ∧
      mid.reg 29#5 = s.reg 29#5+8#64 ∧ mid.reg 30#5 = s.reg 30#5+8#64 ∧
      mid.reg 7#5 = s.reg 7#5-1#64 ∧ mid.pc = s.pc+22#64) :
    let t := execute [scalar (.branch .ne 7 0 (-22#64)) 4] mid
    t.mem = s.mem ∧ t.reg 5#5 = s.reg 5#5 ||| (s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 30#5)) ∧
    t.reg 29#5 = s.reg 29#5+8#64 ∧ t.reg 30#5 = s.reg 30#5+8#64 ∧ t.reg 7#5 = s.reg 7#5-1#64 ∧
    t.pc = if s.reg 7#5 = 1#64 then s.pc+26#64 else s.pc := by
  obtain ⟨mem,val,left,right,cnt,loc⟩ := frame
  have last : mid.reg 7#5 = 0#64 ↔ s.reg 7#5 = 1#64 := by rw [cnt]; bv_omega
  dsimp only
  rw [compare_back]
  by_cases final : s.reg 7#5 = 1#64
  · rw [if_pos (last.mpr final),if_pos final]
    refine ⟨mem,val,left,right,cnt,?_⟩
    change mid.pc+4#64 = _
    rw [loc,BitVec.add_assoc]
    rfl
  · rw [if_neg (fun h => final (last.mp h)),if_neg final]
    refine ⟨mem,val,left,right,cnt,?_⟩
    change mid.pc-22#64 = _
    rw [loc,BitVec.add_sub_cancel]

private theorem comparison_step (s : CPU) :
    let t := execute compareCycle s
    t.mem = s.mem ∧ t.reg 5#5 = s.reg 5#5 ||| (s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 30#5)) ∧
    t.reg 29#5 = s.reg 29#5+8#64 ∧ t.reg 30#5 = s.reg 30#5+8#64 ∧ t.reg 7#5 = s.reg 7#5-1#64 ∧
    t.pc = if s.reg 7#5 = 1#64 then s.pc+26#64 else s.pc := by
  have split : compareCycle = compareCycle.take 7 ++ [scalar (.branch .ne 7 0 (-22#64)) 4] := rfl
  dsimp only
  rw [split,execute_append]
  exact compared_parts s _ (compareBody_effect s)

theorem comparison_loop (s : CPU) (count : s.reg 7#5 = 12#64)
    (n : Nat) (fits : n ≤ 12) : Comparison s (loop compareCycle n s) n := by
  induction n with
  | zero => exact ⟨rfl,rfl,by simp [loop],by simp [loop],by simp [loop],rfl⟩
  | succ n ih =>
    let t := loop compareCycle n s
    have ready := ih (by omega)
    have wherePC : t.pc = s.pc := by simpa only [if_neg (by omega : n ≠ 12)] using ready.pc
    have counter : t.reg 7#5 = 1#64 ↔ n+1 = 12 := by
      rw [ready.count,count,← BitVec.toNat_inj,BitVec.toNat_sub,BitVec.toNat_ofNat]
      have repr : 2^64 - n % 2^64 + 12 = (12-n)+2^64 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      change (2^64 - n % 2^64 + 12) % 2^64 = 1 ↔ _
      rw [repr,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨mem,acc,left,right,cnt,pc⟩ := comparison_step t
    change Comparison s (execute compareCycle t) (n+1)
    refine ⟨mem.trans ready.mem,?_,?_,?_,?_,?_⟩
    · rw [acc,ready.accumulated,ready.mem,ready.left,ready.right,compareOr]
    · rw [left,ready.left,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [right,ready.right,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [cnt,ready.count,BitVec.sub_sub,BitVec.ofNat_add]
    · rw [pc,wherePC]
      by_cases last : n+1 = 12
      · rw [if_pos (counter.mpr last),if_pos last]
      · rw [if_neg (fun h => last (counter.mp h)),if_neg last]

theorem compare_complete (s : CPU) (count : s.reg 7#5 = 12#64) (clear : s.reg 5#5 = 0#64) :
    let a := readFp2 s.mem (s.reg 29#5)
    let b := readFp2 s.mem (s.reg 30#5)
    ((loop compareCycle 12 s).reg 5#5 == 0#64) = pairEqual a.values b.values := by
  rw [(comparison_loop s count 12 (by decide)).accumulated]
  have accumulated : compareOr s 12 =
      ((xorWords (readWords s.mem (s.reg 29#5)) (readWords s.mem (s.reg 30#5))).orReduce |||
       (xorWords (readWords s.mem (s.reg 29#5+48#64)) (readWords s.mem (s.reg 30#5+48#64))).orReduce) := by
    simp [compareOr,clear,readWords,xorWords,Words.orReduce,BitVec.or_assoc,BitVec.add_assoc]
  rw [accumulated]
  have splitOr (x y : Addr) : ((x ||| y) == 0#64) = ((x == 0#64) && (y == 0#64)) := by
    rw [Bool.eq_iff_iff,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,beq_iff_eq,BitVec.or_eq_zero_iff]
  exact (splitOr _ _).trans (congrArg₂ (· && ·) (equality_reduce _ _) (equality_reduce _ _))

end Crypto.BlsG2Add.RISCV64
