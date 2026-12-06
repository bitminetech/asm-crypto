import Proofs.BlsFp6Neg.NestedMemory
import Proofs.BlsG1Double.RISCVSelect
import Proofs.BlsG2Double.RISCVCode
import Proofs.BlsG1Double.SelectMemory

set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG2Double.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG1Double (selectMemory selectWord later_read)
open Crypto.BlsG1Double.RISCV64 (test_cycle select_cycle mask xor_selection)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

def loop (ops : List Op) (n : Nat) (s : CPU) : CPU :=
  Nat.rec s (fun _ t => execute ops t) n

private theorem count_step (total n : Nat) (fits : total < 2^64) (less : n < total) :
    BitVec.ofNat 64 total - BitVec.ofNat 64 n = 1#64 ↔ n+1 = total := by
  rw [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  change (2^64 - n + total) % 2^64 = 1 ↔ _
  have repr : 2^64 - n + total = (total-n)+2^64 := by omega
  rw [repr, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

def scanOr (m : Arm64.Memory) (first : Addr) (init : Addr) : Nat → Addr
  | 0 => init
  | n+1 => scanOr m first init n ||| m.read64 (first+BitVec.ofNat 64 (8*n))

structure Tested (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = s.mem
  accumulator : t.reg 5#5 = scanOr s.mem (s.reg 29#5) (s.reg 5#5) n
  cursor : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8*n)
  counter : t.reg 7#5 = s.reg 7#5 - BitVec.ofNat 64 n

theorem scan_loop (s : CPU) (count : s.reg 7#5 = 12#64) (n : Nat) (within : n ≤ 12) :
    Tested s (loop testCycle n s) n ∧ (loop testCycle n s).pc = (if n = 12 then s.pc+16#64 else s.pc) := by
  induction n with
  | zero => exact ⟨⟨rfl,rfl,by simp [loop],by simp [loop]⟩,rfl⟩
  | succ n ih =>
    let prior := loop testCycle n s
    obtain ⟨old, location⟩ := ih (by omega)
    have before : prior.pc = s.pc := by
      change (loop testCycle n s).pc = _
      rwa [if_neg (by omega : n ≠ 12)] at location
    have dec : prior.reg 7#5 = 1#64 ↔ n+1 = 12 := by
      rw [old.counter,count]
      exact count_step 12 n (by decide) (by omega)
    have step : BlsG1Double.RISCV64.TestStep prior (execute testCycle prior) := test_cycle prior
    change Tested s (execute testCycle prior) (n+1) ∧ _ = _
    refine ⟨⟨step.memory.trans old.memory, ?_, ?_, ?_⟩, ?_⟩
    · rw [step.accumulator, old.accumulator, old.memory, old.cursor, scanOr]
    · rw [step.cursor, old.cursor, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [step.count, old.counter, BitVec.sub_sub, BitVec.ofNat_add]
    · change (execute testCycle prior).pc = _
      rw [step.pc, before]
      by_cases last : n+1 = 12
      · rw [if_pos (dec.mpr last),if_pos last]
      · rw [if_neg (fun h => last (dec.mp h)),if_neg last]

theorem complete_scan (s : CPU) (count : s.reg 7#5 = 12#64) (initial : s.reg 5#5 = 0#64) :
    (loop testCycle 12 s).reg 5#5 = (readFp2 s.mem (s.reg 29#5)).c0.orReduce ||| (readFp2 s.mem (s.reg 29#5)).c1.orReduce := by
  have done := (scan_loop s count 12 (by decide)).1
  rw [done.accumulator, initial]
  simp [scanOr, readFp2, readWords, Words.orReduce, BitVec.or_assoc, BitVec.add_assoc]

structure Selected (s t : CPU) (zero : Bool) (n : Nat) : Prop where
  memory : t.mem = selectMemory s.mem (s.reg 30#5) (s.reg 29#5) (s.reg 31#5) zero n
  original : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8*n)
  computed : t.reg 31#5 = s.reg 31#5 + BitVec.ofNat 64 (8*n)
  destination : t.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8*n)
  counter : t.reg 7#5 = s.reg 7#5 - BitVec.ofNat 64 n
  masked : t.reg 5#5 = s.reg 5#5

theorem select_loop (s : CPU) (count : s.reg 7#5 = 36#64) (reduced : Addr)
    (selected : s.reg 5#5 = mask reduced)
    (dst : (copiedRegion (s.reg 30#5) 36).Valid) (src : (copiedRegion (s.reg 29#5) 36).Valid)
    (computed : (copiedRegion (s.reg 31#5) 36).Valid)
    (aliases : s.reg 30#5 = s.reg 29#5 ∨ (copiedRegion (s.reg 30#5) 36).Disjoint (copiedRegion (s.reg 29#5) 36))
    (separate : (copiedRegion (s.reg 30#5) 36).Disjoint (copiedRegion (s.reg 31#5) 36))
    (n : Nat) (within : n ≤ 36) :
    Selected s (loop selectCycle n s) (reduced == 0#64) n ∧
      (loop selectCycle n s).pc = (if n = 36 then s.pc+36#64 else s.pc) := by
  induction n with
  | zero => exact ⟨⟨rfl,by simp [loop], by simp [loop],by simp [loop],by simp [loop],rfl⟩,rfl⟩
  | succ n ih =>
    let prior := loop selectCycle n s
    obtain ⟨old, location⟩ := ih (by omega)
    have earlier : prior.pc = s.pc := by
      change (loop selectCycle n s).pc = _
      rwa [if_neg (by omega : n ≠ 36)] at location
    have dec : prior.reg 7#5 = 1#64 ↔ n+1 = 36 := by
      rw [old.counter,count]
      exact count_step 36 n (by decide) (by omega)
    have lo : n < 36 := by omega
    have step : BlsG1Double.RISCV64.SelectStep prior (execute selectCycle prior) := select_cycle prior
    change Selected s (execute selectCycle prior) (reduced == 0#64) (n+1) ∧ _ = _
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, step.mask.trans old.masked⟩, ?_⟩
    · rw [step.memory, old.destination, old.original, old.computed, old.masked, selected, xor_selection, old.memory]
      unfold selectMemory
      rw [later_read _ _ _ _ _ _ _ dst src aliases (Nat.le_refl _) lo,
        later_read _ _ _ _ _ _ _ dst computed (.inr separate) (Nat.le_refl _) lo, writeWords]
      by_cases zero : reduced = 0#64
      · simp [selectWord,zero]
      · have bit : (reduced == 0#64) = false := beq_eq_false_iff_ne.mpr zero
        simp [selectWord, zero, bit]
    · rw [step.original,old.original,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [step.computed,old.computed,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [step.destination,old.destination,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [step.count,old.counter,BitVec.sub_sub,BitVec.ofNat_add]
    · change (execute selectCycle prior).pc = _
      rw [step.pc,earlier]
      by_cases last : n+1 = 36
      · rw [if_pos (dec.mpr last),if_pos last]
      · rw [if_neg (fun h => last (dec.mp h)),if_neg last]

theorem select_cursors (s : CPU) (count : s.reg 7#5 = 36#64) (n : Nat) (within : n ≤ 36) :
    (loop selectCycle n s).reg 29#5 = s.reg 29#5+BitVec.ofNat 64 (8*n) ∧
    (loop selectCycle n s).reg 31#5 = s.reg 31#5+BitVec.ofNat 64 (8*n) ∧
    (loop selectCycle n s).reg 30#5 = s.reg 30#5+BitVec.ofNat 64 (8*n) ∧
    (loop selectCycle n s).pc = (if n = 36 then s.pc+36#64 else s.pc) := by
  suffices inv : (loop selectCycle n s).reg 29#5 = s.reg 29#5+BitVec.ofNat 64 (8*n) ∧
      (loop selectCycle n s).reg 31#5 = s.reg 31#5+BitVec.ofNat 64 (8*n) ∧
      (loop selectCycle n s).reg 30#5 = s.reg 30#5+BitVec.ofNat 64 (8*n) ∧
      (loop selectCycle n s).pc = (if n = 36 then s.pc+36#64 else s.pc) ∧
      (loop selectCycle n s).reg 7#5 = s.reg 7#5-BitVec.ofNat 64 n from
    ⟨inv.1,inv.2.1,inv.2.2.1,inv.2.2.2.1⟩
  induction n with
  | zero => simp [loop]
  | succ n ih =>
    obtain ⟨src,tmp,dst,pc,ctr⟩ := ih (by omega)
    let mid := loop selectCycle n s
    have step : BlsG1Double.RISCV64.SelectStep mid (execute selectCycle mid) := select_cycle mid
    have exit : (loop selectCycle n s).reg 7#5 = 1#64 ↔ n+1 = 36 := by
      rw [ctr,count]
      exact count_step 36 n (by decide) (by omega)
    refine ⟨?_,?_,?_,?_,?_⟩
    · change (execute selectCycle (loop selectCycle n s)).reg 29#5 = _
      rw [step.original,src,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · change (execute selectCycle (loop selectCycle n s)).reg 31#5 = _
      rw [step.computed,tmp,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · change (execute selectCycle (loop selectCycle n s)).reg 30#5 = _
      rw [step.destination,dst,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · change (execute selectCycle (loop selectCycle n s)).pc = _
      rw [step.pc,pc,if_neg (by omega : n ≠ 36)]
      by_cases last : n+1 = 36
      · rw [if_pos (exit.mpr last),if_pos last]
      · rw [if_neg (fun h => last (exit.mp h)),if_neg last]
    · change (execute selectCycle (loop selectCycle n s)).reg 7#5 = _
      rw [step.count,ctr,BitVec.sub_sub,BitVec.ofNat_add]

end Crypto.BlsG2Double.RISCV64
