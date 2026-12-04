import Proofs.KzgBitReversal.X86Effects
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.HMACSHA256.X86Return
import Proofs.Poly1305.X86BlockTail

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64

def saveAndAllocate : List Instr := entry.take 7

private theorem prologue_code : saveAndAllocate = saveCode .key := rfl
theorem epilogue_code : exit = returnCode 8#64 4 := rfl

set_option maxRecDepth 8192 in
theorem save_outcome (s : Cpu) (live : s.ms = none) :
    execute saveAndAllocate s = enteredFrame .key s := by
  rw [prologue_code]
  unfold saveCode enteredFrame
  rw [execute_append]
  change step (allocate .key) (X86.run _ s) = _
  rw [run_save_registers _ _ live, allocate_frame]
  simpa [saveSlots, saveRegister] using live

def zeroCode : List Instr := saveAndAllocate ++ entryGuard ++ exit

attribute [local irreducible] execute enteredFrame

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem zero_size_outcome (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rdx = 0#64)
    (guardTarget : canonical (s.rip + 129#64) = true)
    (returnTarget : canonical ((enteredFrame .key s).mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute zeroCode s
    out.rip = (enteredFrame .key s).mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      out.mem = (enteredFrame .key s).mem ∧ out.ms = none ∧
      ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i) := by
  let entered := enteredFrame .key s
  let guarded := execute entryGuard entered
  have pc : canonical (entered.rip + 115#64) = true := by
    rw [entered_frame_pc, BitVec.add_assoc]
    exact guardTarget
  have ready := entry_guard_effect entered ((entered_frame_live .key s).trans live) pc
  obtain ⟨regs, memory, active, guardPC⟩ := ready
  have zeroInFrame : entered.regs.get .rdx = 0#64 :=
    (entered_frame_register .key s .rdx (by decide)).trans zero
  have exitPC : guarded.rip = s.rip + 129#64 := by
    rw [guardPC, zeroInFrame, if_pos rfl, entered_frame_pc, BitVec.add_assoc]
    rfl
  have stack : guarded.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [regs, entered_frame_stack]
    simp [HmacRoutine.locals, BitVec.sub_sub]
  have originalStack : guarded.regs.get .rsp + 8#64 + 48#64 = s.regs.get .rsp := by
    rw [stack, BitVec.add_assoc]
    change s.regs.get .rsp - 56#64 + 56#64 = s.regs.get .rsp
    exact BitVec.sub_add_cancel _ _
  have canReturn : canonical (guarded.mem.readSize .q (guarded.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [originalStack, memory]
    exact returnTarget
  unfold zeroCode
  rw [execute_append, execute_append, save_outcome s live, epilogue_code]
  have final : execute (returnCode 8#64 4) guarded = restoredState guarded 8#64 4 := by
    simpa only [execute, X86.run] using return_run guarded 8#64 4 active canReturn
  rw [final]
  obtain ⟨rsp, link, finalMem⟩ := restored_stack_and_link guarded 8#64 4
  refine ⟨by rwa [originalStack, memory] at link, ?_, finalMem.trans memory,
    (restored_live _ _ _).trans active, ?_⟩
  · rw [rsp, stack, BitVec.add_assoc]
    change s.regs.get .rsp - 56#64 + 64#64 = s.regs.get .rsp + 8#64
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro i
    rw [restored_register, memory, stack]
    have offset : s.regs.get .rsp - 56#64 + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      simp [savedBase, savedOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [offset]
    exact frame_saved_word .key s i

theorem link_preserved (s : Cpu) :
    (enteredFrame .key s).mem.readSize .q (s.regs.get .rsp) =
      s.mem.readSize .q (s.regs.get .rsp) := by
  apply Mem.readN_congr _ _ _ 8
  intro i inside
  apply frame_saved_outside
  have distance : s.regs.get .rsp + BitVec.ofNat 64 i - savedBase s =
      BitVec.ofNat 64 (i + 48) := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [BitVec.add_comm (BitVec.ofNat 64 (i + 48)), BitVec.ofNat_add,
      BitVec.add_comm (BitVec.ofNat 64 i)]
    change s.regs.get .rsp + BitVec.ofNat 64 i =
      (s.regs.get .rsp - 48#64) + (48#64 + BitVec.ofNat 64 i)
    rw [← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [distance, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem zero_size_return (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rdx = 0#64)
    (guardTarget : canonical (s.rip + 129#64) = true)
    (returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute zeroCode s
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.ms = none ∧
      (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)) ∧
      (∀ p, 48 ≤ (p - savedBase s).toNat → out.mem.read p = s.mem.read p) := by
  obtain ⟨returnPC, stack, memory, active, registers⟩ :=
    zero_size_outcome s live zero guardTarget (by rwa [link_preserved])
  exact ⟨returnPC.trans (link_preserved s), stack, active, registers,
    fun p outside => (congrArg (·.read p) memory).trans (frame_saved_outside .key s p outside)⟩

end Crypto.KzgBitReversal.X86_64
