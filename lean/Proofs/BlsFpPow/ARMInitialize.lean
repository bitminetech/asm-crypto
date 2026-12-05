import Proofs.BlsFpPow.ARMCopyPath
import Proofs.BlsFpPow.ARMCall

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.Kzg.FrInverse.ARM64 (subregion_member)

set_option maxRecDepth 12000 in
theorem Invocation.enter {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (captured c.cpu) ∧ WorkingMemory c (captured c.cpu) := by
  have e := capture_effect c.cpu c.stackAligned c.save_aligned c.save_write
  have live : (runDecoded capture c.cpu).status = .Running := by
    rw [e, (captured_fields c.cpu).status]
    exact c.live
  have exactBytes : Checked 0 capture := by decide +kernel
  obtain ⟨events, _, run⟩ := wrapper_fragment exactBytes (by simpa using c.pc) c.wrapperLoaded live
  rw [e] at run
  refine ⟨events, run, WorkingMemory.of_path c run (captured_fields c.cpu).stack ?_⟩
  intro p out
  have outsideSaved : ¬(savedArea c.cpu).Contains p := fun h => out
    (subregion_member c.validStack (by change 848 + 96 ≤ 944; decide) h)
  rw [(captured_fields c.cpu).memory]
  unfold frameMem
  rw [← saved_base]
  exact writeWords_outside _ _ _ 12 _ (caller_outside_delta _ c.save_valid p outsideSaved)

theorem CopyAccess.stack_from_external {base : Word} (c : Invocation base) {s : State}
    (w : WorkingMemory c s) (d : Slot) (src : Word)
    (valid : (copiedRegion src 6).Valid)
    (away : (fullStack c.cpu).Disjoint (copiedRegion src 6))
    (read : ∀ p, (copiedRegion src 6).Contains p → c.cpu.mem.canRead p 1 = true) :
    CopyAccess s (slot c.cpu d).base src := by
  refine ⟨slot_valid c d, valid, .inr ?_, ?_, ?_⟩
  · intro p hit
    exact away p ⟨slot_in_stack c d hit.1, hit.2⟩
  · intro i
    apply w.readable
    exact caller_region_read _ _ valid read _ _ (by change _ ≤ 48; have := i.isLt; omega)
  · intro i
    exact w.stackWrite _ (slot_valid c d) (fun _ => slot_in_stack c d) _ (by change _ ≤ 48; have := i.isLt; omega)

theorem WorkingMemory.unmodified_source {base : Word} (c : Invocation base) {s : State} (w : WorkingMemory c s)
    (source : Region) (valid : source.Valid) (length : 48 ≤ source.bytes)
    (apart : (fullStack c.cpu).Disjoint source) :
    readWords s.mem source.base = readWords c.cpu.mem source.base := by
  apply read_words_of_cells _ _ source valid length
  intro p inside
  exact w.sameOutsideStack p (fun stack => apart p ⟨stack, inside⟩)

theorem CopyResult.keeps_external {base : Word} (c : Invocation base) {s out : State} (w : WorkingMemory c s)
    (d : Slot) {src : Word} (copy : CopyResult s out (slot c.cpu d).base src) :
    ∀ p, ¬(fullStack c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p := by
  intro p outside
  exact (copy.unchanged p (fun h => outside (slot_in_stack c d h))).trans (w.sameOutsideStack p outside)

theorem CopyResult.slot_kept {base : Word} (c : Invocation base) {s out : State}
    (d j : Slot) {src : Word} (copy : CopyResult s out (slot c.cpu d).base src)
    (apart : (slot c.cpu d).Disjoint (slot c.cpu j)) :
    readWords out.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base := by
  apply read_words_of_cells _ _ _ (slot_valid c j) (by change 48 ≤ 48; decide)
  intro p inside
  exact copy.unchanged p (fun hit => apart p ⟨hit, inside⟩)

end Crypto.BlsFpPow.ARM64
