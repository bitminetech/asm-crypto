import Proofs.BlsG1Add.RISCVStandardFill

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (observations DataGrants DataOperand FixedOperands data_grants_append run_core)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append stores_outside read_stores wordRegion
  infinityWord)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure FillRights (s : CPU) : Prop where
  poolValid : (⟨s.reg 29#5,48⟩ : Region).Valid
  outputValid : (pointRegion (s.reg 30#5)).Valid
  separate : (pointRegion (s.reg 30#5)).Disjoint ⟨s.reg 29#5,48⟩
  poolRead : ∀ i : Fin 6, (Access.read (s.reg 29#5+BitVec.ofNat 64 (8 * Fin.val i)) .double).permitted s.mem = true
  store : ∀ i : Fin 18, (Access.write (s.reg 30#5+BitVec.ofNat 64 (8 * Fin.val i)) .double).permitted s.mem = true

def fillWrites (f : Nat → Addr) : Nat → List (Fin 18 × Addr)
  | 0 => []
  | n+1 =>
    let i := n % 6
    have limit : i < 6 := Nat.mod_lt _ (by decide)
    fillWrites f n ++ [(⟨i,by omega⟩,f i),(⟨i+6,by omega⟩,f i),(⟨i+12,by omega⟩,0#64)]

def poolWord (s : CPU) (i : Nat) := s.mem.read64 (s.reg 29#5+BitVec.ofNat 64 (8 * i))

def fillLoop (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => execute fillCode (fillLoop s n)

structure FillFacts (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = storeWords (s.reg 30#5) s.mem (fillWrites (poolWord s) n)
  pool : t.reg 29#5 = s.reg 29#5+BitVec.ofNat 64 (8 * n)
  dst : t.reg 30#5 = s.reg 30#5+BitVec.ofNat 64 (8 * n)
  counter : t.reg 7#5 = BitVec.ofNat 64 (6 - n)
  pc : t.pc = if n = 6 then s.pc+26#64 else s.pc
  stable : ∀ r : Reg, r ≠ 7#5 → r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r

private theorem pool_unchanged (s : CPU) (rights : FillRights s) (n : Nat) (i : Fin 6) :
    (storeWords (s.reg 30#5) s.mem (fillWrites (poolWord s) n)).read64
      (s.reg 29#5+BitVec.ofNat 64 (8 * Fin.val i)) = poolWord s i.val := by
  apply read64_eq_of_cells
  intro j
  apply stores_outside rights.outputValid
  intro bad
  have protectedByte : (⟨s.reg 29#5,48⟩ : Region).Contains
      (s.reg 29#5+BitVec.ofNat 64 (8 * Fin.val i)+BitVec.ofNat 64 j.val) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ rights.poolValid _
      (by change 8 * Fin.val i+j.val < 48; have := i.isLt; have := j.isLt; omega)
  exact rights.separate _ ⟨bad,protectedByte⟩

theorem fill_facts (s : CPU) (rights : FillRights s) (counter : s.reg 7#5 = 6#64)
    (n : Nat) (bound : n ≤ 6) : FillFacts s (fillLoop s n) n := by
  induction n with
  | zero => exact ⟨rfl,by simp [fillLoop],by simp [fillLoop],counter,rfl,fun _ _ _ _ _ => rfl⟩
  | succ k ih =>
    let t := fillLoop s k
    have old : FillFacts s t k := ih (by omega)
    have step := fill_effect t
    have small : k < 6 := by omega
    change FillFacts s (execute fillCode t) (k+1)
    refine ⟨?_,?_,?_,?_,?_,fun r a b c d => (step.stable r a b c d).trans (old.stable r a b c d)⟩
    · have w : t.mem.read64 (t.reg 29#5) = poolWord s k := by
        rw [old.pool,old.memory]
        exact pool_unchanged s rights k ⟨k,small⟩
      rw [step.memory,fillMemory,w,old.dst,old.memory]
      simp [fillWrites,Nat.mod_eq_of_lt small,storeWords_append,storeWords,wordRegion,pointRegion,Crypto.BlsFp12Conjugate.slice,BitVec.ofNat_add,BitVec.add_assoc,Nat.mul_add]
    · rw [step.pool,old.pool,BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
      congr 2
    · rw [step.dst,old.dst,BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
      congr 2
    · rw [step.count,old.counter]
      apply BitVec.eq_of_toNat_eq
      have lo : 6 - k < 2^64 := by omega
      have hi : 6 - (k+1) < 2^64 := by omega
      simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
      change (2^64-1+(6 - k)) % 2^64 = 6 - (k+1)
      rw [show 2^64-1+(6 - k) = 6 - (k+1)+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
    · have stop : BitVec.ofNat 64 (6 - k) = 1#64 ↔ k+1 = 6 := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        change 6 - k = 1 ↔ k+1 = 6
        omega
      rw [step.pc,old.pc,if_neg (by omega : k ≠ 6),old.counter]
      simp only [stop]

theorem fill_outside (s : CPU) (rights : FillRights s) (counter : s.reg 7#5 = 6#64)
    (p : Addr) (away : ¬(pointRegion (s.reg 30#5)).Contains p) :
    (fillLoop s 6).mem.cells p = s.mem.cells p := by
  rw [(fill_facts s rights counter 6 (by decide)).memory]
  exact stores_outside rights.outputValid _ _ _ away

theorem fill_loaded_word (s : CPU) (rights : FillRights s) (counter : s.reg 7#5 = 6#64) (i : Fin 18) :
    (fillLoop s 6).mem.read64 (s.reg 30#5+BitVec.ofNat 64 (8 * Fin.val i)) = infinityWord (poolWord s) i := by
  rw [(fill_facts s rights counter 6 (by decide)).memory]
  have unique : ((fillWrites (poolWord s) 6).map Prod.fst).Nodup := by
    change ((fillWrites (fun _ => 0#64) 6).map Prod.fst).Nodup
    decide +kernel
  have recorded : (i,infinityWord (poolWord s) i) ∈ fillWrites (poolWord s) 6 := by
    fin_cases i <;> simp [fillWrites,infinityWord]
  exact read_stores rights.outputValid _ _ _ _ unique recorded

end Crypto.BlsG1Add.Standard.RISCV64
