import Proofs.BlsFpPow.ARMStandardDigitProduct
import Proofs.BlsFpPow.ARMCopyPath
import Proofs.BlsFpPow.ARMStandardTableProduct
import Proofs.BlsFpPow.ARMFirstDigit

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_outside)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFpPow.ARM64 (copy48 CopyAccess read_copy)

open Crypto.BlsFpPow.ARM64 (selectIndex copyPointers select_index copy_pointers tableOffset)

def topPointers : List Instr := selectIndex ++ copyPointers

theorem top_pointer_bytes : Checked 224 topPointers := by decide +kernel
theorem top_copy_bytes : Checked 248 copy48 := by decide +kernel

theorem top_copy_frame (s : State) : RegisterFrame keepSquare s (runDecoded (topPointers ++ copy48) s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem top_copy {base : Word} (c : Invocation base) {s : State}
    (i : Fin 16) (chosen : s.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 224#64)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧
      readWords out.mem (slot c.cpu 0).base = readWords s.mem (slot c.cpu (tableSlot i)).base ∧
      (∀ j, (slot c.cpu 0).Disjoint (slot c.cpu j) →
        readWords out.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      out.pc = s.pc + 48#64 ∧ out.sp = s.sp ∧ out.status = .Running ∧ WorkingMemory c out ∧
      (imageAt base .wrapper).CodeLoaded out.mem ∧ (imageAt base .product).CodeLoaded out.mem ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x23 = s.readReg64 .x23 := by
  let selected := runDecoded selectIndex s
  let prepared := runDecoded copyPointers selected
  let out := runDecoded copy48 prepared
  have sel := select_index s i.val chosen
  have ptr := copy_pointers selected (tableOffset i.val) sel.offset
  have ptrMem : prepared.mem = s.mem := ptr.memory.trans sel.memory
  have ptrStack : prepared.sp = s.sp := ptr.stack.trans sel.stack
  have pwork := work.move ptrMem ptrStack
  have source : pairSource prepared = (slot c.cpu (tableSlot i)).base := by
    rw [ptr.source, sel.stack, work.stack, slot_table]
    rfl
  have destination : pairTarget prepared = (slot c.cpu 0).base := by
    rw [ptr.target, sel.stack, slot_base, work.stack]; simp
  have separate : (slot c.cpu 0).Disjoint (slot c.cpu (tableSlot i)) :=
    slot_separated c (by change 0 < i.val + 1; omega)
  have grants : CopyAccess prepared (slot c.cpu 0).base (slot c.cpu (tableSlot i)).base := by
    refine ⟨slot_valid c 0, slot_valid c (tableSlot i), .inr separate, ?_, ?_⟩
    · intro k
      exact pwork.stackRead _ (slot_valid c (tableSlot i)) (fun _ => slot_in_stack c (tableSlot i)) _ (by change _ ≤ 48; have := k.isLt; omega)
    · intro k
      exact pwork.stackWrite _ (slot_valid c 0) (fun _ => slot_in_stack c 0) _ (by change _ ≤ 48; have := k.isLt; omega)
  have copied := grants.effect destination source
  have activePrepared : prepared.status = .Running := ptr.status.trans (sel.status.trans live)
  have activeOut : out.status = .Running := copied.live.trans activePrepared
  have preparedPC : prepared.pc = base + 248#64 := by rw [ptr.pc, sel.pc, pc]; bv_omega
  have native : runDecoded topPointers s = prepared := by simp [topPointers, run_append, prepared, selected]
  obtain ⟨_, _, prep⟩ := wrapper_fragment top_pointer_bytes pc wrapper (native.symm ▸ activePrepared)
  rw [native] at prep
  obtain ⟨_, _, cp⟩ := wrapper_fragment top_copy_bytes preparedPC (prep.keeps_code wrapper) activeOut
  have whole := prep.append cp
  have mem : out.mem = copyWords s.mem (slot c.cpu 0).base (slot c.cpu (tableSlot i)).base 6 := by
    rw [copied.memory, destination, source, ptrMem]
  have copiedValid : (copiedRegion (slot c.cpu 0).base 6).Valid := by
    simpa [copiedRegion] using slot_valid c 0
  have saved := top_copy_frame s
  have savedEq : out = runDecoded (topPointers ++ copy48) s := by
    simp only [run_append, out, prepared, topPointers, selected]
  rw [← savedEq] at saved
  refine ⟨out, _, whole, ?_, ?_, ?_, copied.stack.trans ptrStack, activeOut, ?_,
    whole.keeps_code wrapper, whole.keeps_code product, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem, read_copy]
  · intro j apart
    apply read_words_of_cells _ _ _ (slot_valid c j) (by change 48 ≤ 48; decide)
    intro p here
    rw [mem]
    apply copied_outside _ _ _ _ copiedValid p
    intro dst
    exact apart p ⟨by simpa [copiedRegion] using dst, here⟩
  · rw [copied.pc, ptr.pc, sel.pc]; bv_omega
  · refine ⟨copied.stack.trans (ptrStack.trans work.stack), ?_, ?_, ?_, ?_⟩
    · intro p outside
      rw [mem]
      apply Eq.trans (copied_outside _ _ _ _ copiedValid p ?_) (work.sameOutsideStack p outside)
      intro dst
      exact outside (slot_in_stack c 0 (by simpa [copiedRegion] using dst))
    · intro addr size readable
      exact linked_keeps_read whole addr size (work.readable addr size readable)
    · intro addr size
      exact (linked_keeps_write whole addr size).trans (work.writable addr size)
    · intro p saved
      rw [mem]
      exact (copied_outside _ _ _ _ copiedValid p (fun h => slot_saved c 0 p ⟨by simpa [copiedRegion] using h, saved⟩)).trans (work.saved p saved)
  · exact saved.regs 19#5 (by decide)
  · exact saved.regs 20#5 (by decide)
  · exact saved.regs 21#5 (by decide)
  · exact saved.regs 22#5 (by decide)
  · exact saved.regs 23#5 (by decide)

end Crypto.BlsFpPow.ARM64.Standard
