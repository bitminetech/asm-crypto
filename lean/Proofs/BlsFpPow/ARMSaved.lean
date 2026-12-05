import Proofs.BlsFpPow.ARMInitialize

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg (Words)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_word)
open Crypto.Kzg.FrInverse.ARM64 (subregions_disjoint)

def SavedIntact {base : Word} (c : Invocation base) (s : State) : Prop :=
  SameCellsOn (savedArea c.cpu).Contains s.mem (frameMem c.cpu 96#64)

theorem SavedIntact.capture {base : Word} (c : Invocation base) : SavedIntact c (captured c.cpu) := by
  unfold SavedIntact
  rw [(captured_fields c.cpu).memory]
  intro p _
  rfl

theorem SavedIntact.same {base : Word} {c : Invocation base} {s t : State}
    (original : SavedIntact c s) (same : t.mem = s.mem) : SavedIntact c t := by
  unfold SavedIntact
  rw [same]
  exact original

private theorem slot_saved {base : Word} (c : Invocation base) (slotNo : Slot) :
    (slot c.cpu slotNo).Disjoint (savedArea c.cpu) :=
  subregions_disjoint c.validStack (by change 848 + 96 ≤ 944; decide)
    (by change 32 + 48 * slotNo.val + 48 ≤ 848; have := slotNo.isLt; omega)

private theorem child_saved {base : Word} (c : Invocation base) :
    (calleeArea c.cpu).Disjoint (savedArea c.cpu) :=
  subregions_disjoint c.validStack (by change 848 + 96 ≤ 944; decide) (by decide)

theorem SavedIntact.copy {base : Word} {c : Invocation base} {s t : State}
    (original : SavedIntact c s) (d : Slot) {source : Word}
    (written : CopyResult s t (slot c.cpu d).base source) : SavedIntact c t := by
  intro p saved
  exact (written.unchanged p (fun h => slot_saved c d p ⟨h, saved⟩)).trans (original p saved)

theorem SavedIntact.product {base : Word} {c : Invocation base} {s t : State}
    (original : SavedIntact c s) (w : WorkingMemory c s) (d : Slot) {value : Words}
    (result : ProductResult s t value) (dst : s.readReg64 .x0 = (slot c.cpu d).base) : SavedIntact c t := by
  intro p saved
  exact (product_keeps c w result d dst p (fun h => slot_saved c d p ⟨h, saved⟩)
    (fun h => child_saved c p ⟨h, saved⟩)).trans (original p saved)

theorem SavedIntact.output {base : Word} {c : Invocation base} {s t : State}
    (original : SavedIntact c s) {source : Word}
    (written : CopyResult s t (outputArea c.cpu).base source) : SavedIntact c t := by
  intro p saved
  have inStack : (fullStack c.cpu).Contains p :=
    Crypto.Kzg.FrInverse.ARM64.subregion_member c.validStack (by change 848 + 96 ≤ 944; decide) saved
  exact (written.unchanged p (fun written => c.stackOutput p ⟨inStack, written⟩)).trans (original p saved)

theorem SavedIntact.word {base : Word} {c : Invocation base} {s : State} (original : SavedIntact c s)
    (i : Fin 12) : s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  have fromFrame : s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem c.cpu 96#64).read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact original _ (caller_region_contains_offset _ c.save_valid _ (by
      change 8 * i.val + j.val < 96
      have := i.isLt
      have := j.isLt
      omega))
  rw [fromFrame, saved_base, frameMem]
  exact writeWords_word _ _ _ 12 _ i.isLt (by decide)

end Crypto.BlsFpPow.ARM64
