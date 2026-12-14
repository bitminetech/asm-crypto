import Proofs.KzgCellChallenge.ARMCapacity
import Proofs.KzgChallenge.ARMReject

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.CellChallenge.ARM64.Qualified

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem enter_code saveCode restoreCode
  return_code savedRegister read64_eq_of_cells writeWords_canRead writeWords_word writeWords_outside)
open Crypto.Kzg.FrInverse.ARM64 (Restoration restore_effect)
open Crypto.Kzg.Challenge.ARM64.Qualified (restore_status)

structure EntryGrants (s : State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  frameRead : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  frameWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  header : ∀ p ∈ [s.readReg64 .x0, s.readReg64 .x0 + 16#64, s.readReg64 .x1],
    s.mem.canRead p 8 = true ∧ ∀ i : Fin 8, 96 ≤ (p + BitVec.ofNat 64 i.val - (s.sp - 96#64)).toNat

theorem frame_words (s : State) (h : EntryGrants s) {p : BitVec 64}
    (hp : p ∈ [s.readReg64 .x0, s.readReg64 .x0 + 16#64, s.readReg64 .x1]) :
    (frameMem s 96#64).canRead p 8 = true ∧ (frameMem s 96#64).read64 p = s.mem.read64 p := by
  have grant := h.header p hp
  exact ⟨writeWords_canRead _ _ _ _ _ _ grant.1, read64_eq_of_cells _ fun i =>
    writeWords_outside _ _ _ _ _ (grant.2 i)⟩

theorem short_execution (s : State) (h : EntryGrants s)
    (small : (s.mem.read64 (s.readReg64 .x1)).toNat < (required s).toNat) :
    let entry := runDecoded (saveCode 96#64) s
    let checked := runDecoded checkOps entry
    let marked := runDecoded shortOps checked
    let out := runDecoded (restoreCode 96#64) marked
    checked.pc = s.pc + 84#64 ∧ marked.pc = s.pc + 384#64 ∧
      out.readReg64 .x0 = 1#64 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
      out.mem = frameMem s 96#64 ∧ out.status = s.status ∧
      ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
  dsimp only
  rw [enter_code s _ h.aligned h.frameAligned h.frameWrite]
  let entry := enteredState s 96#64
  let checked := runDecoded checkOps entry
  let marked := runDecoded shortOps checked
  have m := frame_words s h (p := s.readReg64 .x0) (by simp)
  have n := frame_words s h (p := s.readReg64 .x0 + 16#64) (by simp)
  have cap := frame_words s h (p := s.readReg64 .x1) (by simp)
  have guard := guard_effect entry m.1 n.1 cap.1
  have short : (entry.mem.read64 (entry.readReg64 .x1)).toNat < (required entry).toNat := by
    change ((frameMem s 96#64).read64 (s.readReg64 .x1)).toNat <
      (scratchWord ((frameMem s 96#64).read64 (s.readReg64 .x0))
        ((frameMem s 96#64).read64 (s.readReg64 .x0 + 16#64))).toNat
    rw [cap.2, m.2, n.2]
    exact small
  have pc : checked.pc = s.pc + 84#64 := by
    rw [show checked.pc = _ from guard.pc, if_neg (Nat.not_le.mpr short)]
    change s.pc + 28#64 + 56#64 = _
    rw [BitVec.add_assoc]
    rfl
  have stack : marked.sp = s.sp - 96#64 := guard.stack
  have mem : marked.mem = frameMem s 96#64 := guard.memory
  have live : marked.status = s.status := guard.live
  have ready : Restoration s marked := by
    refine ⟨stack, ?_, ?_, ?_⟩
    · rw [State.spAligned, stack, h.frameAligned]
      rfl
    · intro i
      rw [stack, mem]
      exact writeWords_canRead _ _ _ _ _ _ (h.frameRead i)
    · intro i
      rw [stack, mem]
      exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  obtain ⟨ret, sp, ram, status, saved⟩ := restore_effect ready
  refine ⟨pc, ?_, ?_, ret, sp, ram.trans mem, status.trans live, saved⟩
  · change checked.pc + 4#64 + 296#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · change (runDecoded (restoreCode 96#64) marked).readReg64 .x0 = _
    rw [return_code marked _ ready.aligned ready.readable, restore_status]
    rfl

#print axioms short_execution
end Crypto.Kzg.CellChallenge.ARM64.Qualified
