import Proofs.AES128CTR.ARM64MixRound
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (addImm subImm reserveLocals reserve_locals releaseLocals release_locals)
open Crypto.Keccak256.ARM64 (decodeChunk)

def mixStack (s : Arm64.State) : BitVec 64 := s.sp - 64#64

def mixEntry (s : Arm64.State) : Arm64.State :=
  clearIndex (runDecoded loadRowMasksCode (runDecoded [subImm .sp .sp 64#12] s))

def mixSuccess : Arm64.Instr := .moveWide .W64 .MOVZ .x0 0#16 0

def mixReturnCode : List Arm64.Instr := [mixSuccess, addImm .sp .sp 64#12, .ret .lr]

set_option maxRecDepth 4096 in
theorem mix_frame_bound :
    mixInstructions[1]?.bind decodeChunk = some (subImm .sp .sp 64#12) ∧
      ((mixInstructions.drop (0x14c / 4)).take 3).mapM decodeChunk = some mixReturnCode := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem mix_entry_effect (s : Arm64.State) (reads : RowMaskAccess (reserveLocals s 64#12)) :
    let out := mixEntry s
    RowMasks out ∧ out.mem = s.mem ∧ out.sp = mixStack s ∧ out.status = s.status ∧
      out.pc = s.pc + 24#64 ∧ mixRowIndex out = 0#64 ∧ mixBuffer out = mixBuffer s ∧
      mixKeyBuffer out = mixKeyBuffer s ∧ mixColumnMode out = mixColumnMode s ∧ out.readReg64 .lr = s.readReg64 .lr := by
  let reserved := reserveLocals s 64#12
  have entered : runDecoded [subImm .sp .sp 64#12] s = reserved := reserve_locals s 64#12
  let masked := runDecoded loadRowMasksCode reserved
  obtain ⟨masks, mem, status, sp, pc, dest, key, mode, lr⟩ := load_row_masks_effect reserved reads
  unfold mixEntry
  rw [entered, clear_index_effect]
  change RowMasks ((masked.writeReg64 .x10 0#64).advancePC) ∧ _
  refine ⟨⟨masks.right4, masks.left12, masks.right8, masks.left8, masks.right12, masks.left4⟩,
    mem, sp, status, ?_, rfl, dest, key, ?_, lr⟩
  · change masked.pc + 4#64 = _
    rw [pc]
    change s.pc + 4#64 + 16#64 + 4#64 = _
    simp [BitVec.add_assoc]
  · have flag : masked.readReg64 .x2 = s.readReg64 .x2 := mode
    change (masked.readReg64 .x2 != 0#64) = (s.readReg64 .x2 != 0#64)
    rw [flag]

theorem mix_success_effect (s : Arm64.State) :
    runDecoded [mixSuccess] s = (s.writeReg64 .x0 0#64).advancePC := by
  simp [mixSuccess, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg]

theorem mix_return_effect (s : Arm64.State) :
    runDecoded mixReturnCode s =
      (releaseLocals ((s.writeReg64 .x0 0#64).advancePC) 64#12).setPC (s.readReg64 .lr) := by
  change runDecoded [.ret .lr]
    (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 64#12) (runDecoded [mixSuccess] s)) = _
  rw [mix_success_effect, release_locals]
  rfl

structure MixAccess (s : Arm64.State) : Prop where
  masks : RowMaskAccess (reserveLocals s 64#12)
  aligned : mixStack s &&& 15#64 = 0#64
  dataRead : ∀ i : Fin 8, s.mem.canRead (planeAddress (mixBuffer s) i) 8 = true
  dataWrite : ∀ i : Fin 8, s.mem.canWrite (planeAddress (mixBuffer s) i) 8 = true
  scratchRead : mixColumnMode s = true → ∀ i : Fin 8, s.mem.canRead (planeAddress (mixStack s) i) 8 = true
  scratchWrite : mixColumnMode s = true → ∀ i : Fin 8, s.mem.canWrite (planeAddress (mixStack s) i) 8 = true
  separate : mixColumnMode s = true → MixPlaneSeparation (mixBuffer s) (mixStack s)
  keyRead : ∀ i : Fin 8, s.mem.canRead (planeAddress (mixKeyBuffer s) i) 8 = true
  keyOutsideData : ∀ i j : Fin 8,
    64 ≤ ((planeAddress (mixKeyBuffer s) i + BitVec.ofNat 64 j.val) - mixBuffer s).toNat
  keyOutsideScratch : mixColumnMode s = true → ∀ i j : Fin 8,
    64 ≤ ((planeAddress (mixKeyBuffer s) i + BitVec.ofNat 64 j.val) - mixStack s).toNat

def executeMix (s : Arm64.State) : Arm64.State := runDecoded mixReturnCode (runMixRound (mixEntry s))

attribute [local irreducible] mixEntry runMixRound

theorem mix_entry_grants (s : Arm64.State) (access : MixAccess s) : MixRoundAccess (mixEntry s) := by
  let prepared := mixEntry s
  obtain ⟨masks, mem, sp, _, _, _, buffer, key, mode, _⟩ := mix_entry_effect s access.masks
  have mode' (enabled : mixColumnMode prepared = true) := mode.symm.trans enabled
  refine ⟨⟨masks, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change ((prepared.sp &&& 15#64) == 0#64) = true
    rw [sp, access.aligned]
    decide +kernel
  · intro i
    rw [mem, buffer]
    exact access.dataRead i
  · intro i
    rw [mem, buffer]
    exact access.dataWrite i
  · intro active i
    rw [mem, sp]
    exact access.scratchWrite (mode' active) i
  · intro active
    rw [buffer, sp]
    exact access.separate (mode' active)
  · intro active i
    rw [mem, sp]
    exact access.scratchRead (mode' active) i
  · intro i
    rw [mem, key]
    exact access.keyRead i
  · intro i j
    rw [key, buffer]
    exact access.keyOutsideData i j
  · intro active i j
    rw [sp, key]
    exact access.keyOutsideScratch (mode' active) i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem mix_execution_effect (s : Arm64.State) (access : MixAccess s) :
    let out := executeMix s
    planeFrom out (mixBuffer s) = mixRound (planeFrom s (mixBuffer s)) (planeFrom s (mixKeyBuffer s)) (mixColumnMode s) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.readReg64 .lr ∧
      (∀ p, 64 ≤ (p - mixBuffer s).toNat → (mixColumnMode s = true → 64 ≤ (p - mixStack s).toNat) →
        out.mem.cells p = s.mem.cells p) ∧
      (∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true) ∧
      (∀ p n, s.mem.canWrite p n = true → out.mem.canWrite p n = true) := by
  let prepared := mixEntry s
  obtain ⟨_, mem, sp, status, _, zero, buffer, key, mode, lr⟩ := mix_entry_effect s access.masks
  have mode' (enabled : mixColumnMode prepared = true) := mode.symm.trans enabled
  have grants := mix_entry_grants s access
  let done := runMixRound prepared
  obtain ⟨value, doneSP, doneStatus, _, doneLR, kept, readable, writable⟩ := mix_round_effect prepared grants zero
  have ret : executeMix s = (releaseLocals ((done.writeReg64 .x0 0#64).advancePC) 64#12).setPC (done.readReg64 .lr) := mix_return_effect done
  rw [ret]
  refine ⟨?_, ?_, doneStatus.trans status, doneLR.trans lr, ?_, ?_, ?_⟩
  · change planeFrom done (mixBuffer s) = _
    have data : planeFrom prepared (mixBuffer prepared) = planeFrom s (mixBuffer s) := by
      funext i
      change prepared.mem.read64 (planeAddress (mixBuffer prepared) i) = s.mem.read64 (planeAddress (mixBuffer s) i)
      rw [mem, buffer]
    have keyData : planeFrom prepared (mixKeyBuffer prepared) = planeFrom s (mixKeyBuffer s) := by
      funext i
      change prepared.mem.read64 (planeAddress (mixKeyBuffer prepared) i) = s.mem.read64 (planeAddress (mixKeyBuffer s) i)
      rw [mem, key]
    rw [congrArg (planeFrom done) buffer.symm, value, data, keyData, mode]
  · change done.sp + 64#64 = s.sp
    rw [doneSP, sp, mixStack]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro p data scratch
    change done.mem.cells p = s.mem.cells p
    rw [kept p (by rwa [buffer]) (fun h => by rw [sp]; exact scratch (mode' h)), mem]
  · intro p n allowed
    change done.mem.canRead p n = true
    apply readable
    rwa [mem]
  · intro p n allowed
    change done.mem.canWrite p n = true
    apply writable
    rwa [mem]

end Crypto.AES128CTR.ARM64
