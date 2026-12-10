import Proofs.BlsFpPow.ARMStandardDigitProduct
import Proofs.BlsFpPow.ARMCopyPath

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

-- The nonzero-digit product is in dead table slot zero; copy it to the accumulator.
def scratchPointers : List Instr := [addImm .x11 .sp 48, addImm .x12 .sp 0]

theorem scratch_pointer_bytes : Checked 396 scratchPointers := by decide +kernel
theorem scratch_copy_bytes : Checked 404 copy48 := by decide +kernel

theorem scratch_pointers (s : State) :
    let t := runDecoded scratchPointers s
    pairSource t = s.sp + 48#64 ∧ pairTarget t = s.sp ∧ t.sp = s.sp ∧
      t.pc = s.pc + 8#64 ∧ t.mem = s.mem ∧ t.status = s.status := by
  simp (config := {decide := true}) [scratchPointers, pairSource, pairTarget, addImm, runDecoded,
    execInstWithSvc, execAddSubImm, evalAddSub, State.setPC, State.advancePC, State.readReg,
    State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    Reg.x11, Reg.x12, addWithCarry64_add, BitVec.add_assoc]

theorem scratch_copy_frame (s : State) : RegisterFrame keepSquare s (runDecoded (scratchPointers ++ copy48) s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem scratch_copy {base : Word} (c : Invocation base) {s : State}
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 396#64)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧
      readWords out.mem (slot c.cpu 0).base = readWords s.mem (slot c.cpu 1).base ∧
      (∀ j, (slot c.cpu 0).Disjoint (slot c.cpu j) →
        readWords out.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      out.pc = s.pc + 32#64 ∧ out.sp = s.sp ∧ out.status = .Running ∧ WorkingMemory c out ∧
      (imageAt base .wrapper).CodeLoaded out.mem ∧ (imageAt base .product).CodeLoaded out.mem ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x23 = s.readReg64 .x23 := by
  let prepared := runDecoded scratchPointers s
  let out := runDecoded copy48 prepared
  have ptr := scratch_pointers s
  have pwork := work.move ptr.2.2.2.2.1 ptr.2.2.1
  have source : pairSource prepared = (slot c.cpu 1).base := by
    rw [ptr.1, slot_base, work.stack]; rfl
  have destination : pairTarget prepared = (slot c.cpu 0).base := by
    rw [ptr.2.1, slot_base, work.stack]; simp
  have separate : (slot c.cpu 0).Disjoint (slot c.cpu 1) :=
    slot_separated c (by decide : (0 : Slot).val < (1 : Slot).val)
  have grants : CopyAccess prepared (slot c.cpu 0).base (slot c.cpu 1).base := by
    refine ⟨slot_valid c 0, slot_valid c 1, .inr separate, ?_, ?_⟩
    · intro i
      exact pwork.stackRead _ (slot_valid c 1) (fun _ => slot_in_stack c 1) _ (by change _ ≤ 48; have := i.isLt; omega)
    · intro i
      exact pwork.stackWrite _ (slot_valid c 0) (fun _ => slot_in_stack c 0) _ (by change _ ≤ 48; have := i.isLt; omega)
  have copied := grants.effect destination source
  have activePrepared : prepared.status = .Running := ptr.2.2.2.2.2.trans live
  have activeOut : out.status = .Running := copied.live.trans activePrepared
  have preparedPC : prepared.pc = base + 404#64 := by rw [ptr.2.2.2.1, pc]; bv_omega
  obtain ⟨_, _, prep⟩ := wrapper_fragment scratch_pointer_bytes pc wrapper activePrepared
  obtain ⟨_, _, cp⟩ := wrapper_fragment scratch_copy_bytes preparedPC (prep.keeps_code wrapper) activeOut
  have whole := prep.append cp
  have mem : out.mem = copyWords s.mem (slot c.cpu 0).base (slot c.cpu 1).base 6 := by
    rw [copied.memory, destination, source, ptr.2.2.2.2.1]
  have copiedValid : (copiedRegion (slot c.cpu 0).base 6).Valid := by
    simpa [copiedRegion] using slot_valid c 0
  have saved := scratch_copy_frame s
  have savedEq : out = runDecoded (scratchPointers ++ copy48) s := by
    simp only [run_append, out, prepared]
  rw [← savedEq] at saved
  refine ⟨out, _, whole, ?_, ?_, ?_, copied.stack.trans ptr.2.2.1, activeOut, ?_,
    whole.keeps_code wrapper, whole.keeps_code product, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem, read_copy]
  · intro j apart
    apply read_words_of_cells _ _ _ (slot_valid c j) (by change 48 ≤ 48; decide)
    intro p here
    rw [mem]
    apply copied_outside _ _ _ _ copiedValid p
    intro dst
    exact apart p ⟨by simpa [copiedRegion] using dst, here⟩
  · rw [copied.pc, ptr.2.2.2.1]; bv_omega
  · refine ⟨copied.stack.trans (ptr.2.2.1.trans work.stack), ?_, ?_, ?_, ?_⟩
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
