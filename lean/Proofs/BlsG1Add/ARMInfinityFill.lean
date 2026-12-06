import Proofs.BlsG1Add.ARMInfinityMemory


set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def poolWord (s : State) (i : Nat) : Word := s.mem.read64 (poolPtr s + BitVec.ofNat 64 (8*i))

structure FillRights (s : State) : Prop where
  poolValid : (copiedRegion (poolPtr s) 6).Valid
  targetValid : (pointRegion (infinityDst s)).Valid
  separate : (pointRegion (infinityDst s)).Disjoint (copiedRegion (poolPtr s) 6)
  poolRead : ∀ j : Fin 6, s.mem.canRead (poolPtr s + BitVec.ofNat 64 (8*j.val)) 8 = true
  targetWrite : ∀ j : Fin 18, s.mem.canWrite (infinityDst s + BitVec.ofNat 64 (8*j.val)) 8 = true

def fillPairs : Nat → List Arm64.Instr
  | 0 => []
  | k+1 => fillPairs k ++ materializePair

structure FillFacts (s t : State) (n : Nat) : Prop where
  mem : t.mem = storeWords (infinityDst s) s.mem (fillPlan (poolWord s) n)
  pool : poolPtr t = poolPtr s+BitVec.ofNat 64 (16*n)
  dest : infinityDst t = infinityDst s+BitVec.ofNat 64 (16*n)
  sp : t.sp = s.sp
  pc : t.pc = s.pc+BitVec.ofNat 64 (20*n)
  live : t.status = s.status

theorem pool_after_fill {s t : State} {n : Nat} (rights : FillRights s)
    (past : FillFacts s t n) (i : Fin 6) :
    t.mem.read64 (poolPtr s + BitVec.ofNat 64 (8*i.val)) = poolWord s i.val := by
  apply read64_eq_of_cells
  intro j
  rw [past.mem, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply stores_outside rights.targetValid
  intro overlap
  apply rights.separate _ ⟨overlap, ?_⟩
  exact caller_region_contains_offset _ rights.poolValid _
    (by change 8*i.val+j.val < 48; have := i.isLt; have := j.isLt; omega)

private theorem fill_store_step (s : State) (m : Arm64.Memory) (i : Fin 3) :
    storeInfinityPair m (infinityDst s + BitVec.ofNat 64 (16*i.val))
      (poolWord s (2*i.val)) (poolWord s (2*i.val+1)) =
    storeWords (infinityDst s) m (infinityStores (poolWord s) i) := by
  fin_cases i <;>
    simp (config := {decide := true}) [storeInfinityPair, copyTwo, infinityStores, infinityLocations,
      infinityWord, storeWords, wordRegion, BlsFp12Conjugate.slice, pointRegion, BitVec.add_assoc]

theorem fill_result (s : State) (rights : FillRights s) (n : Nat) (bound : n ≤ 3) :
    FillFacts s (runDecoded (fillPairs n) s) n := by
  induction n with
  | zero => refine ⟨rfl, ?_, ?_, rfl, ?_, rfl⟩ <;> simp [fillPairs, runDecoded]
  | succ k ih =>
    let t := runDecoded (fillPairs k) s
    have past : FillFacts s t k := ih (by omega)
    have fits : k < 3 := by omega
    have rd (j : Fin 6) : t.mem.canRead (poolPtr s+BitVec.ofNat 64 (8*j.val)) 8 = true := by
      rw [past.mem]
      exact reads_after_stores _ _ _ _ _ (rights.poolRead j)
    have wr (j : Fin 18) : t.mem.canWrite (infinityDst s+BitVec.ofNat 64 (8*j.val)) 8 = true := by
      rw [past.mem, writes_after_stores]
      exact rights.targetWrite j
    have off0 : 8*(2*k) = 16*k := by omega
    have off1 : 8*(2*k+1) = 16*k+8 := by omega
    have r0 := rd ⟨2*k, by omega⟩
    have r1 := rd ⟨2*k+1, by omega⟩
    have x0 := wr ⟨2*k, by omega⟩
    have x1 := wr ⟨2*k+1, by omega⟩
    have y0 := wr ⟨2*k+6, by omega⟩
    have y1 := wr ⟨2*k+7, by omega⟩
    have z0 := wr ⟨2*k+12, by omega⟩
    have z1 := wr ⟨2*k+13, by omega⟩
    change _ at r0 r1 x0 x1 y0 y1 z0 z1
    simp only [off0, off1, show 8*(2*k+6) = 16*k+48 by omega,
      show 8*(2*k+7) = 16*k+48+8 by omega, show 8*(2*k+12) = 16*k+96 by omega,
      show 8*(2*k+13) = 16*k+96+8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      at r0 r1 x0 x1 y0 y1 z0 z1
    have effect := infinity_pair t ⟨past.pool ▸ r0, past.pool ▸ r1⟩
      ⟨past.dest ▸ x0, past.dest ▸ x1⟩ ⟨past.dest ▸ y0, past.dest ▸ y1⟩
      ⟨past.dest ▸ z0, past.dest ▸ z1⟩
    rw [fillPairs, run_append]
    refine ⟨?_, ?_, ?_, effect.sp.trans past.sp, ?_, effect.live.trans past.live⟩
    · have low := pool_after_fill rights past ⟨2*k, by omega⟩
      have high := pool_after_fill rights past ⟨2*k+1, by omega⟩
      simp only [off0, off1, BitVec.ofNat_add, ← BitVec.add_assoc] at low high
      rw [effect.memory, past.pool, past.dest, low, high]
      have exactStore := fill_store_step s t.mem ⟨k, fits⟩
      change _ at exactStore
      rw [exactStore, past.mem, fillPlan, dif_pos fits, storeWords_append]
    · rw [effect.pool, past.pool, BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 by rfl,
        ← BitVec.ofNat_add]
      congr 2
    · rw [effect.dest, past.dest, BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 by rfl,
        ← BitVec.ofNat_add]
      congr 2
    · rw [effect.pc, past.pc, BitVec.add_assoc, show 20#64 = BitVec.ofNat 64 20 by rfl,
        ← BitVec.ofNat_add]
      congr 2

theorem materialize_pairs : materialize = fillPairs 3 := by rfl

end Crypto.BlsG1Add.ARM64
