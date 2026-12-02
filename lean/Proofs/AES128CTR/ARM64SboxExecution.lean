import Proofs.AES128CTR.ARM64SboxCore
import Proofs.AES128CTR.ARM64SboxFrame

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_word)

def sboxStack (s : Arm64.State) : BitVec 64 := s.sp - 288#64

structure SboxAccess (s : Arm64.State) : Prop where
  aligned : sboxStack s &&& 15#64 = 0#64
  dataRead : ∀ i : Fin 8, s.mem.canRead (sboxBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  dataWrite : ∀ i : Fin 8, s.mem.canWrite (sboxBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stackRead : ∀ (slot : Fin 4) (i : Fin 8),
    s.mem.canRead (sboxSlot (sboxStack s) slot + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stackWrite : ∀ (slot : Fin 4) (i : Fin 8),
    s.mem.canWrite (sboxSlot (sboxStack s) slot + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saveRead : ∀ i : Fin 4, s.mem.canRead (sboxSavedBase (sboxStack s) + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saveWrite : ∀ i : Fin 4, s.mem.canWrite (sboxSavedBase (sboxStack s) + BitVec.ofNat 64 (8 * i.val)) 8 = true
  dataOutsideSave : ∀ (i j : Fin 8), 32 ≤ ((sboxBuffer s + BitVec.ofNat 64 (8 * i.val) +
    BitVec.ofNat 64 j.val) - sboxSavedBase (sboxStack s)).toNat
  saveOutsideData : ∀ (i : Fin 4) (j : Fin 8), 64 ≤ ((sboxSavedBase (sboxStack s) +
    BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - sboxBuffer s).toNat

private def sboxPhases (enter load core store leave : Arm64.State → Arm64.State) (s : Arm64.State) : Arm64.State :=
  leave (store (core (load (enter s))))

def executeSbox (s : Arm64.State) : Arm64.State :=
  sboxPhases (runDecoded sboxEnter) (runDecoded sboxLoadCode) executeSboxCore
    (runDecoded (sboxStoreCode 4)) (runDecoded sboxLeave) s

def SboxResult (s out : Arm64.State) : Prop :=
  readPlanes out.mem (sboxBuffer s) = substitute (readPlanes s.mem (sboxBuffer s)) ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.readReg64 .lr ∧
    (∀ i : Fin 4, out.readReg64 (sboxSavedRegister i.val) = s.readReg64 (sboxSavedRegister i.val)) ∧
    (∀ p, outsideSboxScratch (sboxStack s) p → 32 ≤ (p - sboxSavedBase (sboxStack s)).toNat →
      64 ≤ (p - sboxBuffer s).toNat → out.mem.cells p = s.mem.cells p) ∧
    (∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true) ∧
    (∀ p n, s.mem.canWrite p n = true → out.mem.canWrite p n = true)

set_option maxRecDepth 4096 in
private theorem sbox_phases_effect (enter load compute store leave : Arm64.State → Arm64.State)
    (enterEffect : ∀ s, SboxAccess s →
      (enter s).mem = writeWords s.mem (sboxSavedBase (sboxStack s)) (fun i => s.readReg64 (sboxSavedRegister i)) 4 ∧
        (enter s).sp = sboxStack s ∧ (enter s).status = s.status ∧ SboxPointers s (enter s))
    (loadEffect : ∀ s, (∀ i : Fin 8, s.mem.canRead (sboxBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true) →
      squareInputs (load s) = readPlanes s.mem (sboxBuffer s) ∧ (load s).mem = s.mem ∧
        (load s).sp = s.sp ∧ (load s).status = s.status ∧ SboxPointers s (load s))
    (computeEffect : ∀ s, SboxScratch s →
      squareInputs (compute s) = substitute (squareInputs s) ∧ SboxScratch (compute s) ∧
        (compute s).sp = s.sp ∧ (compute s).status = s.status ∧ SboxCoreFrame s (compute s))
    (storeEffect : ∀ s, s.spAligned = true →
      (∀ i : Fin 8, s.mem.canWrite (sboxBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true) →
      (store s).mem = writeWords s.mem (sboxBuffer s) (fun i => squareInputs s (Fin.ofNat 8 i)) 8 ∧
        (store s).sp = s.sp ∧ (store s).status = s.status ∧ (store s).readReg64 .lr = s.readReg64 .lr)
    (leaveEffect : ∀ s, s.spAligned = true →
      (∀ i : Fin 4, s.mem.canRead (sboxSavedBase s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) →
      (leave s).mem = s.mem ∧ (leave s).sp = s.sp + 288#64 ∧ (leave s).status = s.status ∧
        (leave s).pc = s.readReg64 .lr ∧ (∀ i : Fin 4, (leave s).readReg64 (sboxSavedRegister i.val) =
          s.mem.read64 (sboxSavedBase s.sp + BitVec.ofNat 64 (8 * i.val))))
    (s : Arm64.State) (access : SboxAccess s) : SboxResult s (sboxPhases enter load compute store leave s) := by
  let entered := enter s
  obtain ⟨saveMem, enterSP, enterStatus, enterPtrs⟩ := enterEffect s access
  let loaded := load entered
  have dataAllowed (i : Fin 8) : entered.mem.canRead (sboxBuffer entered + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [saveMem, enterPtrs.data]
    exact writeWords_canRead _ _ _ _ _ _ (access.dataRead i)
  obtain ⟨loadValue, loadMem, loadSP, loadStatus, loadPtrs⟩ := loadEffect entered dataAllowed
  have input : squareInputs loaded = readPlanes s.mem (sboxBuffer s) := by
    rw [loadValue, enterPtrs.data, saveMem]
    funext i
    apply read64_eq_of_cells
    intro j
    exact writeWords_outside _ _ _ _ _ (access.dataOutsideSave i j)
  have loadedSP : loaded.sp = sboxStack s := loadSP.trans enterSP
  have loadedMem : loaded.mem = writeWords s.mem (sboxSavedBase (sboxStack s))
      (fun i => s.readReg64 (sboxSavedRegister i)) 4 := loadMem.trans saveMem
  have loadedScratch : SboxScratch loaded := by
    refine ⟨?_, ?_, ?_⟩
    · change ((loaded.sp &&& 15#64) == 0#64) = true
      simp [loadedSP, access.aligned]
    · intro slot i
      rw [loadedSP, loadedMem]
      exact writeWords_canRead _ _ _ _ _ _ (access.stackRead slot i)
    · intro slot i
      rw [loadedSP, loadedMem, writeWords_canWrite]
      exact access.stackWrite slot i
  let core := compute loaded
  obtain ⟨coreValue, coreScratch, coreSP, coreStatus, frame⟩ := computeEffect loaded loadedScratch
  have coreBuffer : sboxBuffer core = sboxBuffer s := frame.pointers.data.trans (loadPtrs.data.trans enterPtrs.data)
  have outputAllowed (i : Fin 8) : core.mem.canWrite (sboxBuffer core + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [coreBuffer]
    apply frame.writable
    rw [loadedMem, writeWords_canWrite]
    exact access.dataWrite i
  let stored := store core
  obtain ⟨storeMem, storeSP, storeStatus, storeLR⟩ := storeEffect core coreScratch.aligned outputAllowed
  have writtenMem : stored.mem = writeWords core.mem (sboxBuffer s)
      (fun i => substitute (readPlanes s.mem (sboxBuffer s)) (Fin.ofNat 8 i)) 8 := by
    rw [storeMem, coreBuffer, coreValue, input]
  have stack : stored.sp = sboxStack s := storeSP.trans (coreSP.trans loadedSP)
  have lr : stored.readReg64 .lr = s.readReg64 .lr :=
    storeLR.trans (frame.pointers.returnAddress.trans (loadPtrs.returnAddress.trans enterPtrs.returnAddress))
  have restoreAllowed (i : Fin 4) : stored.mem.canRead
      (sboxSavedBase stored.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [writtenMem, stack]
    apply writeWords_canRead
    apply frame.readable
    rw [loadedMem]
    exact writeWords_canRead _ _ _ _ _ _ (access.saveRead i)
  have restoreAligned : stored.spAligned = true := by
    change ((stored.sp &&& 15#64) == 0#64) = true
    simp [stack, access.aligned]
  obtain ⟨retMem, retSP, retStatus, retPC, retRegs⟩ := leaveEffect stored restoreAligned restoreAllowed
  unfold SboxResult sboxPhases
  refine ⟨?_, ?_, retStatus.trans (storeStatus.trans (coreStatus.trans (loadStatus.trans enterStatus))),
    retPC.trans lr, ?_, ?_, ?_, ?_⟩
  · change readPlanes (leave stored).mem (sboxBuffer s) = _
    rw [retMem, writtenMem]
    funext i
    unfold readPlanes
    rw [writeWords_word _ _ _ _ _ i.isLt (by decide)]
    exact congrArg (substitute (readPlanes s.mem (sboxBuffer s))) (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  · change (leave stored).sp = _
    rw [retSP, stack, sboxStack, BitVec.sub_eq_add_neg]
    simp [BitVec.add_assoc]
  · intro i
    rw [retRegs, stack]
    calc
      _ = core.mem.read64 (sboxSavedBase (sboxStack s) + BitVec.ofNat 64 (8 * i.val)) := by
        rw [writtenMem]
        apply read64_eq_of_cells
        intro j
        exact writeWords_outside _ _ _ _ _ (access.saveOutsideData i j)
      _ = loaded.mem.read64 (sboxSavedBase (sboxStack s) + BitVec.ofNat 64 (8 * i.val)) := by
        apply read64_eq_of_cells
        intro j
        apply frame.cells
        rw [loadedSP]
        exact fun slot => saved_register_outside_slot (sboxStack s) i j slot
      _ = _ := by
        rw [loadedMem]
        exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  · intro p outsideScratch outsideSaved outsideData
    change (leave stored).mem.cells p = s.mem.cells p
    rw [retMem, writtenMem]
    refine (writeWords_outside _ _ _ _ _ outsideData).trans ?_
    have outside : outsideSboxScratch loaded.sp p := by rwa [loadedSP]
    rw [frame.cells p outside, loadedMem]
    exact writeWords_outside _ _ _ _ _ outsideSaved
  · intro p n allowed
    change (leave stored).mem.canRead p n = true
    rw [retMem, writtenMem]
    apply writeWords_canRead
    apply frame.readable
    rw [loadedMem]
    exact writeWords_canRead _ _ _ _ _ _ allowed
  · intro p n allowed
    change (leave stored).mem.canWrite p n = true
    rw [retMem, writtenMem, writeWords_canWrite]
    apply frame.writable
    rwa [loadedMem, writeWords_canWrite]

attribute [local irreducible] executeSboxCore sboxEnter sboxLoadCode sboxLeave sboxStoreCode

set_option maxRecDepth 4096 in
theorem sbox_execution_effect (s : Arm64.State) (access : SboxAccess s) : SboxResult s (executeSbox s) := by
  unfold executeSbox
  refine sbox_phases_effect _ _ _ _ _ ?_ ?_ ?_ ?_ sbox_leave_effect s access
  · intro state grants
    obtain ⟨mem, sp, _, status, _, ptr, lr⟩ := sbox_enter_effect state grants.aligned grants.saveWrite
    exact ⟨mem, sp, status, ⟨ptr, lr⟩⟩
  · intro state reads
    obtain ⟨out, ptr, mem, status, sp, _, lr⟩ := sbox_load_effect state reads
    exact ⟨out, mem, sp, status, ⟨ptr, lr⟩⟩
  · intro state scratch
    obtain ⟨value, valid, sp, status, _, preserved⟩ := sbox_core_effect state scratch
    exact ⟨value, valid, sp, status, preserved⟩
  · intro state aligned writes
    have allowed : ∀ i : Fin 8, state.mem.canWrite (sboxStoreAddress 4 state + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
      writes
    obtain ⟨mem, _, _, _, status, sp, _, lr⟩ := sbox_store_effect 4 state aligned allowed
    exact ⟨mem, sp, status, lr⟩

end Crypto.AES128CTR.ARM64
