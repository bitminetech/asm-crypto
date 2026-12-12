import Proofs.BlsFp2AddStandard.X86Saved

namespace Crypto.BlsFp2AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Add.X86_64 (remembered withArguments)
open Crypto.HMACSHA256.X86_64 (saveRegister restoreSlot)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem tail_slot (s : Cpu) (i : Fin 3) :
    (returned s).regs.get (slotReg i) =
      s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (slotOffset i - 8)) := by
  fin_cases i <;>
    simp (config := {decide := true}) [returned, beforeReturn, reloads, restoreSlot, slotReg,
      slotOffset, savedReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

theorem tail_other (s : Cpu) (i : Fin 6) (h : 3 ≤ i.val) :
    (returned s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  fin_cases i <;>
    simp_all (config := {decide := true}) [returned, beforeReturn, reloads, restoreSlot,
      savedReg, Regs.get_set_ne]

theorem upper_other (s : Cpu) (i : Fin 6) :
    (withArguments true s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  fin_cases i <;> simp (config := {decide := true}) [withArguments, savedReg, Regs.get_set_ne]

theorem entered_other (s : Cpu) (i : Fin 6) (h : 3 ≤ i.val) :
    (entered s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  fin_cases i <;>
    simp_all (config := {decide := true}) [entered, spills, saveRegister, remembered, savedReg, Regs.get_set_ne]

theorem saved_not_sp (i : Fin 6) : savedReg i ≠ .rsp := by fin_cases i <;> decide

attribute [local irreducible] lowDone highDone

theorem Run.saved {sha : Bool} {base : Val} {c : Call sha base} {head low middle high tail : List Event}
    (r : Run c head low middle high tail) (i : Fin 6) :
    (native sha base c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
  by_cases tracked : i.val < 3
  · let j : Fin 3 := ⟨i.val, tracked⟩
    have register : slotReg j = savedReg i := by
      unfold slotReg
      congr
    have sp := (child_return r.highReady r.highResult).2
    have shift : (highDone sha base c.cpu).regs.get .rsp + BitVec.ofNat 64 (slotOffset j - 8) =
        (frame c.cpu).base + BitVec.ofNat 64 (slotOffset j) := by
      rw [sp]
      have lower : 8 ≤ slotOffset j := by have := j.isLt; unfold slotOffset; omega
      have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel lower)
      rw [BitVec.ofNat_add] at eq
      change c.cpu.regs.get .rsp - 24#64 + _ = c.cpu.regs.get .rsp - 32#64 + _
      change _ + 8#64 = _ at eq
      bv_omega
    unfold native
    rw [← register, tail_slot, shift]
    exact r.savedslot j
  · have high := r.highResult.regs i
    have low := r.lowResult.regs i
    change (highDone sha base c.cpu).regs.get (savedReg i) = (highEntry sha base c.cpu).regs.get (savedReg i) at high
    change (lowDone sha base c.cpu).regs.get (savedReg i) = (lowEntry sha base c.cpu).regs.get (savedReg i) at low
    unfold native
    rw [tail_other _ i (by omega), high]
    unfold highEntry
    rw [branch_preserves_reg _ _ _ _ _ (saved_not_sp i)]
    unfold upperPrep
    rw [upper_other, low]
    unfold lowEntry
    rw [branch_preserves_reg _ _ _ _ _ (saved_not_sp i)]
    exact entered_other _ i (by omega)

end Crypto.BlsFp2AddStandard.X86_64
