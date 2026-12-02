import Proofs.AES128CTR.ARM64EncryptRound
import Proofs.AES128CTR.Cipher

namespace Crypto.AES128CTR.ARM64

open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def scheduleAt (s : Arm64.State) (r : Fin 11) : BitVec 64 :=
  scheduleRegister s + BitVec.ofNat 64 (64 * r.val)

def readSchedule (s : Arm64.State) (r : Fin 11) : Planes 64 := planeFrom s (scheduleAt s r)

def encryptRounds (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => executeEncryptRound (encryptRounds s n)

def roundValues (keys : Fin 11 → Planes 64) (value : Planes 64) : Nat → Planes 64
  | 0 => value
  | n + 1 => mixRound (substitute (roundValues keys value n)) (keys (Fin.ofNat 11 (n + 1))) (n != 9)

theorem round_values_encrypt (keys : Fin 11 → Planes 64) (input : Planes 64) :
    roundValues keys (xorPlanes input (keys 0)) 10 = encryptPlanes keys input := by
  rfl

def EncryptScheduleOutside (s : Arm64.State) : Prop :=
  ∀ (r : Fin 11) (i j : Fin 8), OutsideRoundFootprint s (planeAddress (scheduleAt s r) i + BitVec.ofNat 64 j.val)

attribute [local irreducible] executeEncryptRound

set_option maxRecDepth 4096 in
theorem encrypt_rounds_effect (s : Arm64.State) (init : roundRegister s = 1#64)
    (access : ∀ r : Fin 10, EncryptRoundAccess (encryptRounds s r.val) r)
    (disjoint : EncryptScheduleOutside s) (count : Nat) (bound : count ≤ 10) :
    let out := encryptRounds s count
    planeFrom out (blocksRegister s) = roundValues (readSchedule s) (planeFrom s (blocksRegister s)) count ∧
      scheduleRegister out = scheduleRegister s ∧ blocksRegister out = blocksRegister s ∧
      roundRegister out = BitVec.ofNat 64 (count + 1) ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = (if count = 10 then s.pc + 40#64 else s.pc) ∧ EncryptRoundMemory s out := by
  induction count with
  | zero => exact ⟨rfl, rfl, rfl, init, rfl, rfl, rfl, ⟨fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h⟩⟩
  | succ n ih =>
    let i : Fin 10 := ⟨n, by omega⟩
    let prior := encryptRounds s n
    obtain ⟨priorValue, schedule, blocks, current, sp, status, pc, frame⟩ := ih (by omega)
    obtain ⟨value, scheduleAfter, blocksAfter, next, spAfter, statusAfter, pcAfter, frameAfter⟩ :=
      encrypt_round_effect prior i current (access i)
    refine ⟨?_, scheduleAfter.trans schedule, blocksAfter.trans blocks, next, spAfter.trans sp, statusAfter.trans status,
      ?_, ⟨?_, fun p m h => frameAfter.readable p m (frame.readable p m h),
        fun p m h => frameAfter.writable p m (frame.writable p m h)⟩⟩
    · change planeFrom (executeEncryptRound prior) (blocksRegister s) = _
      have pointer : encryptRoundKey prior i = scheduleAt s (Fin.ofNat 11 (n + 1)) := by
        unfold encryptRoundKey scheduleAt
        rw [schedule]
        have fit : n + 1 < 11 := by omega
        change scheduleRegister s + BitVec.ofNat 64 (64 * (n + 1)) =
          scheduleRegister s + BitVec.ofNat 64 (64 * ((n + 1) % 11))
        rw [Nat.mod_eq_of_lt fit]
      have key : planeFrom prior (encryptRoundKey prior i) = readSchedule s (Fin.ofNat 11 (n + 1)) := by
        rw [pointer]
        funext j
        change prior.mem.read64 (planeAddress (scheduleAt s (Fin.ofNat 11 (n + 1))) j) =
          s.mem.read64 (planeAddress (scheduleAt s (Fin.ofNat 11 (n + 1))) j)
        apply read64_eq_of_cells
        intro k
        exact frame.cells _ (disjoint (Fin.ofNat 11 (n + 1)) j k)
      rw [congrArg (planeFrom (executeEncryptRound prior)) blocks.symm, value, key, blocks, priorValue]
      rfl
    · change (executeEncryptRound prior).pc = _
      rw [pcAfter, pc, if_neg (by omega : n ≠ 10)]
      change (if n = 9 then s.pc + 40#64 else s.pc) = _
      by_cases last : n = 9
      · subst n
        rfl
      · simp [last, show n + 1 ≠ 10 by omega]
    · intro p outside
      have original : OutsideRoundFootprint prior p := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [blocks]
          exact outside.data
        · rw [sboxStack, sp]
          exact outside.substitution
        · rw [sboxStack, sp]
          exact outside.saved
        · rw [mixStack, sp]
          exact outside.columns
      exact (frameAfter.cells p original).trans (frame.cells p outside)

end Crypto.AES128CTR.ARM64
