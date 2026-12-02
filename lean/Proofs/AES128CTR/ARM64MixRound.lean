import Proofs.AES128CTR.ARM64MixLoop

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_canRead writeWords_canWrite writeWords_outside writeWords_word)
open Crypto.Keccak256.ARM64 (decodeChunk)

def clearMixIndex : Arm64.Instr := .moveWide .W64 .MOVZ .x10 0#16 0

set_option maxRecDepth 4096 in
theorem clear_mix_index_bound :
    mixInstructions[0x14 / 4]?.bind decodeChunk = some clearMixIndex ∧
    mixInstructions[0x128 / 4]?.bind decodeChunk = some clearMixIndex := by
  decide +kernel

def clearIndex (s : Arm64.State) : Arm64.State := runDecoded [clearMixIndex] s

theorem clear_index_effect (s : Arm64.State) :
    clearIndex s = (s.writeReg64 .x10 0#64).advancePC := by
  simp [clearIndex, clearMixIndex, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg]

def mixKeyBuffer (s : Arm64.State) : BitVec 64 := s.readReg64 .x1

structure MixRoundAccess (s : Arm64.State) extends MixLoopAccess s where
  scratchRead : mixColumnMode s = true → ∀ i : Fin 8, s.mem.canRead (planeAddress s.sp i) 8 = true
  keyRead : ∀ i : Fin 8, s.mem.canRead (planeAddress (mixKeyBuffer s) i) 8 = true
  keyOutsideData : ∀ i j : Fin 8,
    64 ≤ ((planeAddress (mixKeyBuffer s) i + BitVec.ofNat 64 j.val) - mixBuffer s).toNat
  keyOutsideScratch : mixColumnMode s = true → ∀ i j : Fin 8,
    64 ≤ ((planeAddress (mixKeyBuffer s) i + BitVec.ofNat 64 j.val) - s.sp).toNat

def runMixRound (s : Arm64.State) : Arm64.State :=
  applyRoundKey .round (clearIndex (completeMixColumns (runMixRows s 8))) 8

attribute [local irreducible] runMixRows completeMixColumns applyRoundKey

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem mix_round_effect (s : Arm64.State) (access : MixRoundAccess s) (zero : mixRowIndex s = 0#64) :
    let out := runMixRound s
    planeFrom out (mixBuffer s) = mixRound (planeFrom s (mixBuffer s)) (planeFrom s (mixKeyBuffer s)) (mixColumnMode s) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 304#64 ∧
      out.readReg64 .lr = s.readReg64 .lr ∧
      (∀ p, 64 ≤ (p - mixBuffer s).toNat → (mixColumnMode s = true → 64 ≤ (p - s.sp).toNat) →
        out.mem.cells p = s.mem.cells p) ∧
      (∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true) ∧
      (∀ p n, s.mem.canWrite p n = true → out.mem.canWrite p n = true) := by
  let rows := runMixRows s 8
  let columns := completeMixColumns rows
  obtain ⟨rowMem, _, _, _⟩ := run_mix_rows_effect s access.toMixLoopAccess zero 8 (by decide)
  obtain ⟨colData, colMem, colBuffer, colKey, _, colLR, colSP, colStatus, colPC⟩ :=
    mix_rows_and_columns s access.toMixLoopAccess zero access.scratchRead
  let ready := clearIndex columns
  have reset : ready = (columns.writeReg64 .x10 0#64).advancePC := clear_index_effect columns
  have readyData : roundKeyStateBase .round ready = mixBuffer s := by
    rw [reset]
    exact colBuffer
  have readyKey : roundKeyBase .round ready = mixKeyBuffer s := by
    rw [reset]
    exact colKey
  have readyZero : roundKeyOffset .round ready = 0#64 := by
    rw [reset] <;> rfl
  have readyMem : ready.mem = columns.mem := by rw [reset] <;> rfl
  have readySP : ready.sp = s.sp := by rw [reset]; exact colSP
  have readyStatus : ready.status = s.status := by rw [reset]; exact colStatus
  have readyLR : ready.readReg64 .lr = s.readReg64 .lr := by rw [reset]; exact colLR
  have readyPC : ready.pc = s.pc + 276#64 := by
    rw [reset]
    change columns.pc + 4#64 = _
    rw [colPC]
    simp [BitVec.add_assoc]
  have validRead (p : BitVec 64) (n : Nat) (allowed : s.mem.canRead p n = true) : ready.mem.canRead p n = true := by
    have rowRead : rows.mem.canRead p n = true := by
      rw [rowMem]
      exact (mix_prefix_grants s 8 p n).1 allowed
    rw [readyMem, colMem]
    by_cases mode : mixColumnMode s = true
    · rw [if_pos mode]
      exact writeWords_canRead _ _ _ _ _ _ rowRead
    · rwa [if_neg mode]
  have validWrite (p : BitVec 64) (n : Nat) : ready.mem.canWrite p n = s.mem.canWrite p n := by
    rw [readyMem, colMem, rowMem]
    by_cases mode : mixColumnMode s = true
    · rw [if_pos mode, writeWords_canWrite, (mix_prefix_grants s 8 p n).2]
    · rw [if_neg mode, (mix_prefix_grants s 8 p n).2]
  have keyAccess : RoundKeyAccess .round ready := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rw [readyData]
      exact validRead _ _ (access.dataRead i)
    · intro i
      rw [readyKey]
      exact validRead _ _ (access.keyRead i)
    · intro i
      rw [readyData, validWrite]
      exact access.dataWrite i
    · intro i j
      rw [readyData, readyKey]
      exact access.keyOutsideData i j
  have outside (p : BitVec 64) (data : 64 ≤ (p - mixBuffer s).toNat)
      (scratch : mixColumnMode s = true → 64 ≤ (p - s.sp).toNat) : ready.mem.cells p = s.mem.cells p := by
    rw [readyMem, colMem, rowMem]
    have preserve := mix_prefix_outside s 8 (by decide) p data scratch
    by_cases mode : mixColumnMode s = true
    · rw [if_pos mode]
      exact (writeWords_outside _ _ _ _ _ data).trans preserve
    · rwa [if_neg mode]
  let out := applyRoundKey .round ready 8
  obtain ⟨outMem, _, _, _, sp, status, lr, pc⟩ := apply_round_key_effect .round ready 8 (by decide) readyZero keyAccess
  refine ⟨?_, sp.trans readySP, status.trans readyStatus, ?_, lr.trans readyLR, ?_, ?_, ?_⟩
  · change planeFrom out (mixBuffer s) = _
    funext i
    unfold planeFrom
    rw [outMem, readyData, writeWords_word _ _ _ _ _ i.isLt (by decide), roundKeyWord, readyData, readyKey, readyMem]
    have value := congrFun colData i
    change columns.mem.read64 (mixBuffer s + BitVec.ofNat 64 (8 * i.val)) = _ at value
    have origKey : columns.mem.read64 (planeAddress (mixKeyBuffer s) i) = s.mem.read64 (planeAddress (mixKeyBuffer s) i) := by
      have sameRead : ready.mem.read64 (planeAddress (mixKeyBuffer s) i) = s.mem.read64 (planeAddress (mixKeyBuffer s) i) := by
        apply read64_eq_of_cells
        intro j
        exact outside _ (access.keyOutsideData i j) (fun mode => access.keyOutsideScratch mode i j)
      rwa [readyMem] at sameRead
    change columns.mem.read64 (mixKeyBuffer s + BitVec.ofNat 64 (8 * i.val)) = _ at origKey
    rw [value, origKey] <;> rfl
  · change out.pc = _
    rw [pc, readyPC]
    simp [BitVec.add_assoc]
  · intro p data scratch
    change out.mem.cells p = _
    rw [outMem, readyData]
    exact (writeWords_outside _ _ _ _ _ data).trans (outside p data scratch)
  · intro p n allowed
    change out.mem.canRead p n = true
    rw [outMem]
    exact writeWords_canRead _ _ _ _ _ _ (validRead p n allowed)
  · intro p n allowed
    change out.mem.canWrite p n = true
    rwa [outMem, writeWords_canWrite, validWrite]

end Crypto.AES128CTR.ARM64
