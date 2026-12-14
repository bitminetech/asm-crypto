import Proofs.BlsG2Double.ARMSelect
import Proofs.BlsG2Double.ARMLinked
import Proofs.BlsG1Double.SelectMemory

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Double.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (selectMemory later_read)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)

structure SelectionRights (s : State) : Prop where
  sourceValid : (copiedRegion (original s) 36).Valid
  computedValid : (copiedRegion (computed s) 36).Valid
  outputValid : (copiedRegion (target s) 36).Valid
  aliases : target s = original s ∨
    (copiedRegion (target s) 36).Disjoint (copiedRegion (original s) 36)
  computedApart : (copiedRegion (target s) 36).Disjoint (copiedRegion (computed s) 36)
  sourceRead : ∀ i : Fin 36, s.mem.canRead (original s + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true
  computedRead : ∀ i : Fin 36, s.mem.canRead (computed s + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true
  outputWrite : ∀ i : Fin 36, s.mem.canWrite (target s + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true

def pairs : Nat → List Instr
  | 0 => []
  | n+1 => (pairs n ++ selectPair) ++ [selectBack]

structure Selected (s t : State) (n : Nat) : Prop where
  memory : t.mem = selectMemory s.mem (target s) (original s) (computed s) s.pstate.z (2 * n)
  original : original t = original s + BitVec.ofNat 64 ((16 : Nat) * n)
  computed : computed t = computed s + BitVec.ofNat 64 ((16 : Nat) * n)
  target : target t = target s + BitVec.ofNat 64 ((16 : Nat) * n)
  pc : t.pc = if n = 18 then s.pc + 28#64 else s.pc
  counter : t.readReg64 .x14 = 18#64 - BitVec.ofNat 64 n
  sp : t.sp = s.sp
  flag : t.pstate.z = s.pstate.z
  live : t.status = s.status

structure CursorFrame (last next : State) : Prop where
  memory : next.mem = last.mem
  original : original next = original last
  computed : computed next = computed last
  target : target next = target last
  counter : next.readReg64 .x14 = last.readReg64 .x14
  stack : next.sp = last.sp
  zero : next.pstate.z = last.pstate.z
  status : next.status = last.status

private theorem cursor_set_pc (last : State) (nextPC : Word) : CursorFrame last (last.setPC nextPC) := by
  cases last
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem branch_keeps (last : State) : CursorFrame last (execute selectBack last) := by
  rw [loop_execute]
  by_cases h : last.readReg64 .x14 = 0#64
  · rw [if_pos h]
    exact cursor_set_pc _ _
  · rw [if_neg h]
    exact cursor_set_pc _ _


theorem selection_windows {s mid : State} {k : Nat} (grants : SelectionRights s)
    (prior : Selected s mid k) (within : k < 18) :
    mid.mem.canRead (original mid) 8 = true ∧ mid.mem.canRead (original mid + 8#64) 8 = true ∧
    mid.mem.canRead (computed mid) 8 = true ∧ mid.mem.canRead (computed mid + 8#64) 8 = true ∧
    mid.mem.canWrite (target mid) 8 = true ∧ mid.mem.canWrite (target mid + 8#64) 8 = true := by
  have low : 2 * k < 36 := by omega
  have high : 2 * k+1 < 36 := by omega
  have lowOff : 8*(2 * k) = 16 * k := by omega
  have highOff : 8*(2 * k+1) = 16 * k+8 := by omega
  have sourceRead (i : Fin 36) : mid.mem.canRead (original s + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true := by
    rw [prior.memory, selectMemory]
    exact writeWords_canRead _ _ _ _ _ _ (grants.sourceRead i)
  have computedRead (i : Fin 36) : mid.mem.canRead (computed s + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true := by
    rw [prior.memory, selectMemory]
    exact writeWords_canRead _ _ _ _ _ _ (grants.computedRead i)
  have outputWrite (i : Fin 36) : mid.mem.canWrite (target s + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true := by
    rw [prior.memory, selectMemory, writeWords_canWrite]
    exact grants.outputWrite i
  have lo1 := sourceRead ⟨2 * k, low⟩
  have hi1 := sourceRead ⟨2 * k+1, high⟩
  have lo2 := computedRead ⟨2 * k, low⟩
  have hi2 := computedRead ⟨2 * k+1, high⟩
  have lo3 := outputWrite ⟨2 * k, low⟩
  have hi3 := outputWrite ⟨2 * k+1, high⟩
  simp only [lowOff, highOff, BitVec.ofNat_add, ← BitVec.add_assoc] at lo1 hi1 lo2 hi2 lo3 hi3
  exact ⟨prior.original.symm ▸ lo1, prior.original.symm ▸ hi1,
    prior.computed.symm ▸ lo2, prior.computed.symm ▸ hi2,
    prior.target.symm ▸ lo3, prior.target.symm ▸ hi3⟩

theorem selection (s : State) (grants : SelectionRights s) (initial : s.readReg64 .x14 = 18#64)
    (n : Nat) (bound : n ≤ 18) :
    Selected s (runDecoded (pairs n) s) n := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;> simp [pairs, runDecoded, initial]
  | succ k ih =>
    let mid := runDecoded (pairs k) s
    have prior : Selected s mid k := ih (by omega)
    have low : 2 * k < 36 := by omega
    have high : 2 * k+1 < 36 := by omega
    have lowOff : 8*(2 * k) = 16 * k := by omega
    obtain ⟨lo1, hi1, lo2, hi2, lo3, hi3⟩ := selection_windows grants prior (by omega)
    have step := select_pair mid lo1 hi1 lo2 hi2 lo3 hi3
    have word (i : Nat) (later : 2 * k ≤ i) (fit : i < 36) :
        (if s.pstate.z then mid.mem.read64 (original s + BitVec.ofNat 64 ((8 : Nat) * i))
          else mid.mem.read64 (computed s + BitVec.ofNat 64 ((8 : Nat) * i))) =
          BlsG1Double.selectWord s.mem (original s) (computed s) s.pstate.z i := by
      rw [prior.memory, selectMemory]
      cases z : s.pstate.z
      · exact later_read _ _ _ _ _ _ _ grants.outputValid grants.computedValid (.inr grants.computedApart) later fit
      · exact later_read _ _ _ _ _ _ _ grants.outputValid grants.sourceValid grants.aliases later fit
    let last := runDecoded selectPair mid
    have countdown : last.readReg64 .x14 = 18#64 - BitVec.ofNat 64 (k+1) := by
      rw [show last.readReg64 .x14 = _ from step.counter, prior.counter, BitVec.ofNat_add]
      bv_omega
    have branch : (execute selectBack last).pc = if k+1 = 18 then s.pc + 28#64 else s.pc := by
      have previous : mid.pc = s.pc := prior.pc.trans (if_neg (by omega))
      have now : last.pc = s.pc + 24#64 := step.pc.trans (congrArg (· + 24#64) previous)
      have fit : k+1 < 2^64 := by omega
      have zero : last.readReg64 .x14 = 0#64 ↔ k+1 = 18 := by
        rw [countdown, ← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
        change (2^64 - (k+1) + 18) % 2^64 = 0 ↔ _
        omega
      rw [loop_execute]
      split
      · rename_i h
        rw [if_pos (zero.mp h)]
        change last.pc + 4#64 = _
        rw [now, BitVec.add_assoc]
        rfl
      · rename_i h
        rw [if_neg (fun atEnd => h (zero.mpr atEnd))]
        change last.pc + 18446744073709551592#64 = _
        rw [now, BitVec.add_assoc, show 24#64 + 18446744073709551592#64 = 0#64 by decide, BitVec.add_zero]
    have unchanged := branch_keeps last
    obtain ⟨mem, src, computed, dst, count, sp, z, status⟩ := unchanged
    rw [pairs, run_append, run_append]
    change Selected s (execute selectBack last) (k+1)
    refine ⟨?_, ?_, ?_, ?_, branch, count.trans countdown, (sp.trans step.sp).trans prior.sp,
      (z.trans step.flag).trans prior.flag, (status.trans step.live).trans prior.live⟩
    · rw [mem, step.memory, prior.target, selectedWord, selectedWord, prior.flag, prior.original, prior.computed]
      simp only [BitVec.add_zero, ← BitVec.ofNat_add, BitVec.add_assoc]
      rw [← lowOff, show 8*(2 * k)+8 = 8*(2 * k+1) by omega,
        word _ (by omega) low, word _ (by omega) high, prior.memory]
      unfold selectMemory
      rw [show 2*(k+1) = (2 * k+1)+1 by omega, writeWords, writeWords]
    · rw [src, step.original, prior.original, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 ((16 : Nat) * k) + BitVec.ofNat 64 16) = _
      rw [← BitVec.ofNat_add]
      congr 2
    · rw [computed, step.computed, prior.computed, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 ((16 : Nat) * k) + BitVec.ofNat 64 16) = _
      rw [← BitVec.ofNat_add]
      congr 2
    · rw [dst, step.target, prior.target, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 ((16 : Nat) * k) + BitVec.ofNat 64 16) = _
      rw [← BitVec.ofNat_add]
      congr 2

end Crypto.BlsG2Double.ARM64
