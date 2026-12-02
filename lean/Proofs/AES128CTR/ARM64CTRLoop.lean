import Proofs.AES128CTR.ARM64CTRIteration

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.ChaCha20 (atByte atByte_add)

def runCtrBatches (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runCtrIteration (runCtrBatches s n)

def remaining (s : Arm64.State) : Nat := (s.readReg64 .x22).toNat
def completed (s : Arm64.State) (n : Nat) : Nat := min (remaining s) (64 * n)
def ctrBatches (s : Arm64.State) : Nat := (remaining s + 63) / 64

theorem completed_succ (size n : Nat) :
    min size (64 * (n + 1)) = min size (64 * n) + min 64 (size - 64 * n) := by
  rw [Nat.mul_succ]
  by_cases consumed : size ≤ 64 * n
  · rw [Nat.min_eq_left (by omega : size ≤ 64 * n + 64), Nat.min_eq_left consumed,
      Nat.sub_eq_zero_of_le consumed]
    simp
  · rw [Nat.min_eq_right (by omega : 64 * n ≤ size)]
    by_cases full : 64 ≤ size - 64 * n
    · rw [Nat.min_eq_right (by omega : 64 * n + 64 ≤ size), Nat.min_eq_left full]
    · rw [Nat.min_eq_left (by omega : size ≤ 64 * n + 64), Nat.min_eq_right (by omega : size - 64 * n ≤ 64)]
      omega

theorem repeat_add {α : Type} (f : α → α) (seed : α) (n m : Nat) :
    Nat.repeat f m (Nat.repeat f n seed) = Nat.repeat f (n + m) seed := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ]
    change f (Nat.repeat f m (Nat.repeat f n seed)) = f (Nat.repeat f (n + m) seed)
    rw [ih]

structure CtrBatchesAccess (s : Arm64.State) (schedule : Crypto.Reference.AES128Schedule) (count : Nat) : Prop where
  iteration : ∀ i < count, CtrIterationAccess (runCtrBatches s i)
  keys : ∀ i < count, ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (encrypt4Schedule (batchEncryptEntry (ctrBatchStart (runCtrBatches s i))) r) b =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) schedule r.val (by omega)

attribute [local irreducible] runCtrIteration

set_option maxRecDepth 8192 in
theorem ctr_batches_effect (s : Arm64.State) (count : Nat)
    (access : ∀ i < count, CtrIterationAccess (runCtrBatches s i)) :
    let out := runCtrBatches s count
    remaining out = remaining s - 64 * count ∧
    out.readReg64 .x20 = atByte (s.readReg64 .x20) (completed s count) ∧
    out.readReg64 .x21 = atByte (s.readReg64 .x21) (completed s count) ∧
    out.readReg64 .x19 = s.readReg64 .x19 ∧ ctrMode out = ctrMode s ∧
    counterRegisters out = Nat.repeat (fun c => CounterWords.advance c (ctrMode s)) (4 * count) (counterRegisters s) ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc := by
  induction count with
  | zero => simp [runCtrBatches, completed, atByte, Nat.repeat]
  | succ n ih =>
    let prior := runCtrBatches s n
    obtain ⟨oldCount, src, dst, key, mode, counter, sp, live, pc⟩ :=
      ih (fun i hi => access i (by omega))
    obtain ⟨_, nextSrc, nextDst, nextCount, nextKey, nextMode, nextCtr, nextSP, nextLive, nextPC⟩ :=
      ctr_iteration_raw_effect prior (access n (by omega))
    have activeCount : min 64 (prior.readReg64 .x22).toNat = min 64 (remaining s - 64 * n) := by
      change min 64 (remaining prior) = _
      rw [show remaining prior = _ from oldCount]
    have smaller : BitVec.ofNat 64 (min 64 (prior.readReg64 .x22).toNat) ≤ prior.readReg64 .x22 := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.min_le_left 64 (prior.readReg64 .x22).toNat; omega)]
      exact Nat.min_le_right _ _
    have total : completed s n + min 64 (prior.readReg64 .x22).toNat = completed s (n + 1) := by
      rw [activeCount, completed, completed, completed_succ]
    refine ⟨?_, ?_, ?_, nextKey.trans key, nextMode.trans mode, ?_, nextSP.trans sp,
      nextLive.trans live, nextPC.trans pc⟩
    · change ((runCtrIteration prior).readReg64 .x22).toNat = _
      rw [nextCount, BitVec.toNat_sub_of_le smaller, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := Nat.min_le_left 64 (prior.readReg64 .x22).toNat; omega), activeCount]
      change remaining prior - min 64 (remaining s - 64 * n) = _
      rw [oldCount, Nat.mul_succ]
      by_cases enough : 64 ≤ remaining s - 64 * n
      · rw [Nat.min_eq_left enough]
        omega
      · rw [Nat.min_eq_right (by omega : remaining s - 64 * n ≤ 64)]
        omega
    · change (runCtrIteration prior).readReg64 .x20 = _
      rw [nextSrc, src, atByte_add, total]
    · change (runCtrIteration prior).readReg64 .x21 = _
      rw [nextDst, dst, atByte_add, total]
    · change counterRegisters (runCtrIteration prior) = _
      rw [nextCtr, mode, counter, repeat_add, Nat.mul_succ]

theorem ctr_loop_exhausted (s : Arm64.State)
    (access : ∀ i < ctrBatches s, CtrIterationAccess (runCtrBatches s i)) :
    let cursor := runCtrBatches s (ctrBatches s)
    let out := runDecoded [ctrExhausted] cursor
    out.readReg64 .x22 = 0#64 ∧ out.pc = s.pc + 0x98#64 ∧ out.sp = s.sp ∧ out.status = s.status := by
  let cursor := runCtrBatches s (ctrBatches s)
  obtain ⟨count, _, _, _, _, _, sp, status, pc⟩ := ctr_batches_effect s (ctrBatches s) access
  have covers : remaining s ≤ 64 * ctrBatches s := by
    unfold ctrBatches
    omega
  have empty : cursor.readReg64 .x22 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    change remaining cursor = 0
    exact count.trans (Nat.sub_eq_zero_of_le covers)
  have branch := exhausted_effect cursor
  rw [if_pos empty] at branch
  dsimp only
  change (runDecoded [ctrExhausted] cursor).readReg64 .x22 = _ ∧ _
  rw [branch]
  exact ⟨empty, congrArg (· + 0x98#64) pc, sp, status⟩

end Crypto.AES128CTR.ARM64
