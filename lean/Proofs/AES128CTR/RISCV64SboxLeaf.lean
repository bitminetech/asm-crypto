import Proofs.AES128CTR.RISCV64SboxPreservation

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.ARM64.Imported (bv_add_sub_add_left)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)

structure SboxLeafSeparation (s : CPU) : Prop where
  sourceOutsideSaved : ∀ i j : Fin 8, 64 ≤
    (laneAddress s i + BitVec.ofNat 64 j.val - sboxSavedBase s).toNat
  savedOutsideOutput : ∀ i j : Fin 8, 64 ≤
    (sboxSavedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - s.reg 10#5).toNat

def sboxEntry (s : CPU) : CPU := runDecoded sboxLoadInputs (runDecoded sboxFrameSave s)

def executeSbox (s : CPU) : CPU := runDecoded sboxFrameRestore (executeSboxBody (sboxEntry s))

private theorem saved_outside_workspace (s entry : CPU) (sp : entry.reg 2#5 = sboxStack s) (i j : Fin 8) :
    OutsideSboxWorkspace entry (sboxSavedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  intro slot
  have lane := i.isLt
  have byte := j.isLt
  have index := slot.isLt
  rw [sboxSlotBase, sboxSlot, sp, sboxSavedBase, BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add, bv_add_sub_add_left, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 256 + (8 * i.val + j.val) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 64 * slot.val < 2 ^ 64)]
  have reduced : (2 ^ 64 - 64 * slot.val + (256 + (8 * i.val + j.val))) % 2 ^ 64 =
      256 + (8 * i.val + j.val) - 64 * slot.val := by
    rw [show 2 ^ 64 - 64 * slot.val + (256 + (8 * i.val + j.val)) =
      256 + (8 * i.val + j.val) - 64 * slot.val + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [reduced]
  omega

attribute [local irreducible] executeSboxBody

theorem sbox_leaf_effect (s : CPU) (apart : SboxLeafSeparation s) :
    let out := executeSbox s
    (fun i => out.mem.read64 (laneAddress s i)) = substitute (sourcePlanes s) ∧
    out.reg 10#5 = 0#64 ∧ out.pc = s.reg 1#5 &&& 0xfffffffffffffffe#64 ∧
    out.reg 2#5 = s.reg 2#5 ∧ (∀ i : Fin 8, out.reg (inputReg i) = s.reg (inputReg i)) ∧
    (∀ p, 64 ≤ (p - sboxSavedBase s).toNat → OutsideSboxWorkspace (sboxEntry s) p →
      64 ≤ (p - s.reg 10#5).toNat → out.mem.cells p = s.mem.cells p) := by
  let saved := runDecoded sboxFrameSave s
  let ready := sboxEntry s
  let body := executeSboxBody ready
  obtain ⟨savedMem, _, savedSP, savedLink, savedPtr⟩ := sbox_save_effect s
  obtain ⟨inputs, readyMem, _, readySP, readyLink, readyPtr⟩ := sbox_inputs_effect saved
  have source : sourcePlanes saved = sourcePlanes s := by
    funext i
    have address : laneAddress saved i = laneAddress s i := by unfold laneAddress; rw [savedPtr]
    unfold sourcePlanes
    rw [address, savedMem]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (apart.sourceOutsideSaved i j))
  obtain ⟨output, bodyPtr⟩ := sbox_body_effect ready
  obtain ⟨bodyLink, bodySP, bodyFrame⟩ := sbox_body_preserves ready
  obtain ⟨restoredMem, restoredPC, restoredSP, restoredPtr, restored⟩ := sbox_restore_effect body
  have stack : ready.reg 2#5 = sboxStack s := readySP.trans savedSP
  have ptr : ready.reg 10#5 = s.reg 10#5 := readyPtr.trans savedPtr
  have mem : ready.mem = sboxSavedMemory s := readyMem.trans savedMem
  have values (i : Fin 8) : body.mem.read64 (sboxSavedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (inputReg i) := by
    have readSaved : body.mem.read64 (sboxSavedBase s + BitVec.ofNat 64 (8 * i.val)) =
        (sboxSavedMemory s).read64 (sboxSavedBase s + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [← mem]
      apply bodyFrame
      · exact saved_outside_workspace s ready stack i j
      · rw [ptr]
        exact apart.savedOutsideOutput i j
    have word := writeWords_word s.mem (sboxSavedBase s) (fun n => s.reg (inputReg (Fin.ofNat 8 n))) 8 i.val i.isLt (by decide)
    have index : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact readSaved.trans (by simpa only [index, sboxSavedMemory] using word)
  unfold executeSbox
  refine ⟨?_, restoredPtr, ?_, ?_, ?_, ?_⟩
  · funext i
    rw [restoredMem]
    have address : laneAddress body i = laneAddress s i := by
      unfold laneAddress
      rw [bodyPtr, ptr]
    rw [← address]
    exact congrFun (output.trans (congrArg substitute (inputs.trans source))) i
  · exact restoredPC.trans (congrArg (· &&& 0xfffffffffffffffe#64) (bodyLink.trans (readyLink.trans savedLink)))
  · rw [restoredSP, bodySP, stack, sboxStack, BitVec.sub_add_cancel]
  · intro i
    rw [restored i, bodySP, stack, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact values i
  · intro p outsideSave outsideWorkspace outsideOutput
    rw [restoredMem]
    have stable := bodyFrame p outsideWorkspace (by rwa [ptr])
    exact stable.trans ((congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) mem).trans
      (writeWords_outside _ _ _ _ _ outsideSave))

end Crypto.AES128CTR.RISCV64
