import Proofs.BlsFpPow.ARMStandardEntry

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_outside)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFpPow.ARM64 (copy48 CopyAccess read_copy fullStack)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

def keepSeed (r : Nat) : Bool := decide (r = 0 ∨ r = 19 ∨ r = 20)

theorem seed_copy_frame (s : State) : RegisterFrame keepSeed s (runDecoded copy48 s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem seed_one_copy_bytes : Checked 52 copy48 := by decide +kernel
theorem seed_base_copy_bytes : Checked 84 copy48 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem copy_external {base : Word} (c : Invocation base) {s : State} (d : Slot) (src : Region) (off : Nat)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 off)
    (target : pairTarget s = (slot c.cpu d).base) (source : pairSource s = src.base)
    (valid : src.Valid) (size : src.bytes = 48) (away : (fullStack c.cpu).Disjoint src)
    (readable : ∀ p, src.Contains p → c.cpu.mem.canRead p 1 = true)
    (bytes : Checked off copy48) (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧
      readWords out.mem (slot c.cpu d).base = readWords c.cpu.mem src.base ∧
      (∀ j, (slot c.cpu d).Disjoint (slot c.cpu j) →
        readWords out.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      out.pc = s.pc + 24#64 ∧ out.sp = s.sp ∧ out.status = .Running ∧ WorkingMemory c out ∧
      (imageAt base .wrapper).CodeLoaded out.mem ∧ (imageAt base .product).CodeLoaded out.mem ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x19 = s.readReg64 .x19 ∧
      out.readReg64 .x20 = s.readReg64 .x20 := by
  let out := runDecoded copy48 s
  have separate : (slot c.cpu d).Disjoint src := fun p h => away p ⟨slot_in_stack c d h.1, h.2⟩
  have srcEq : copiedRegion src.base 6 = src := by cases src; simp_all [copiedRegion]
  have srcValid : (copiedRegion src.base 6).Valid := srcEq.symm ▸ valid
  have srcAway : (slot c.cpu d).Disjoint (copiedRegion src.base 6) := srcEq.symm ▸ separate
  have grants : CopyAccess s (slot c.cpu d).base src.base := by
    refine ⟨slot_valid c d, srcValid, .inr srcAway, ?_, ?_⟩
    · intro k
      exact work.readable _ _ (caller_region_read _ _ valid readable _ _ (by rw [size]; have := k.isLt; omega))
    · intro k
      exact work.stackWrite _ (slot_valid c d) (fun _ => slot_in_stack c d) _ (by change _ ≤ 48; have := k.isLt; omega)
  have effect := grants.effect target source
  have active : out.status = .Running := effect.live.trans live
  obtain ⟨events, _, path⟩ := wrapper_fragment bytes pc wrapper active
  have mem : out.mem = copyWords s.mem (slot c.cpu d).base src.base 6 := by rw [effect.memory, target, source]
  have copiedValid : (copiedRegion (slot c.cpu d).base 6).Valid := by simpa [copiedRegion] using slot_valid c d
  have srcSame : readWords s.mem src.base = readWords c.cpu.mem src.base := by
    apply read_words_of_cells _ _ _ valid (by rw [size])
    intro p here
    exact work.sameOutsideStack p (fun stack => away p ⟨stack, here⟩)
  have regs := seed_copy_frame s
  refine ⟨out, events, path, ?_, ?_, effect.pc, effect.stack, active, ?_, path.keeps_code wrapper,
    path.keeps_code product, regs.regs 0#5 (by decide), regs.regs 19#5 (by decide), regs.regs 20#5 (by decide)⟩
  · rw [mem, read_copy, srcSame]
  · intro j apart
    apply read_words_of_cells _ _ _ (slot_valid c j) (by change 48 ≤ 48; decide)
    intro p here
    rw [mem]
    exact copied_outside _ _ _ _ copiedValid p (fun hit => apart p ⟨by simpa [copiedRegion] using hit, here⟩)
  · refine ⟨effect.stack.trans work.stack, ?_, ?_, ?_, ?_⟩
    · intro p outside
      rw [mem]
      exact (copied_outside _ _ _ _ copiedValid p (fun hit => outside (slot_in_stack c d (by simpa [copiedRegion] using hit)))).trans (work.sameOutsideStack p outside)
    · intro p len read; exact linked_keeps_read path p len (work.readable p len read)
    · intro p len; exact (linked_keeps_write path p len).trans (work.writable p len)
    · intro p saved
      rw [mem]
      exact (copied_outside _ _ _ _ copiedValid p (fun hit => slot_saved c d p ⟨by simpa [copiedRegion] using hit, saved⟩)).trans (work.saved p saved)

end Crypto.BlsFpPow.ARM64.Standard
