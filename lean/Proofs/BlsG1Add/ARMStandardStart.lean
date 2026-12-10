import Proofs.BlsG1Add.ARMStandardPlanRun

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Crypto.BlsG1Double (Operation)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_perm writeWords_canRead writeWords_outside read64_eq_of_cells)
open Crypto.BlsFp2Mul (read_field_agree fieldRegion fieldValue)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

def savedRegion (s : Arm64.State) : Region := ⟨s.sp-96#64, 96⟩

theorem saved_slice (s : Arm64.State) : savedRegion s = slice (stackRegion s) 1328 96 := by
  unfold savedRegion slice stackRegion
  congr 1
  bv_omega

theorem saved_valid {base : Word} (c : Invocation base) : (savedRegion c.cpu).Valid := by
  rw [saved_slice]
  exact slice_valid _ _ _ c.stackValid (by change 1424 ≤ 1424; decide) (by decide)

theorem saved_inside {base : Word} (c : Invocation base) (p : Word) :
    (savedRegion c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  rw [saved_slice]
  exact slice_inside _ _ _ c.stackValid (by change 1424 ≤ 1424; decide) (by decide) p

theorem frame_writable {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true := by
  exact caller_region_write _ _ (saved_valid c) (fun p hit => c.writeStack p (saved_inside c p hit)) _ _
    (by change _ ≤ 96; have := i.isLt; omega)

private theorem save_aligned (sp : Word) (h : sp &&& 15#64 = 0#64) : (sp-96#64) &&& 15#64 = 0#64 := by
  exact aligned_sub sp 96#64 h (by decide +kernel)

theorem capture_spec {base : Word} (c : Invocation base) : Captured c.cpu (captured c.cpu) := by
  apply capture_effect _ c.aligned _ (frame_writable c)
  apply save_aligned
  exact beq_iff_eq.mp c.aligned

theorem capture_outside {base : Word} (c : Invocation base) (p : Word)
    (outside : ¬(savedRegion c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [(capture_spec c).memory, frameMem]
  have away := caller_outside_delta _ (saved_valid c) p outside
  change 8*12 ≤ (p-(c.cpu.sp-96#64)).toNat at away
  exact writeWords_outside _ _ _ _ _ away

theorem capture_keeps_inputs {base : Word} (c : Invocation base) (second : Bool) (i : Fin 3) :
    inputValue (layout c.cpu) (captured c.cpu).mem second i = inputValue (layout c.cpu) c.cpu.mem second i := by
  unfold inputValue fieldValue
  apply congrArg Crypto.BlsFpNeg.Words.value
  apply read_field_agree _ (inputSlot_valid (layout_valid c) second i)
  intro p inside
  exact capture_outside c p
    (fun hit => c.stackSource second p ⟨saved_inside c p hit, inputSlot_inside (layout_valid c) second i p inside⟩)

theorem capture_context {base : Word} (c : Invocation base) : Context base c.cpu (captured c.cpu) := by
  have f := capture_spec c
  have pool (op : Operation) (p : Word) (inPool : (constantPool base op).Contains p) :=
    capture_outside c p (fun hit => c.stackPool op p ⟨saved_inside c p hit, inPool⟩)
  constructor
  · intro p; rw [f.memory, frameMem, writeWords_perm]
  · intro p size readable
    rw [f.memory, frameMem]
    exact writeWords_canRead _ _ _ _ _ _ readable
  · intro op
    rw [← c.modulusMatches op]
    have extent : (fieldRegion (constantPool base op).base).Valid := by
      have fit := c.poolValid op
      have size : 48 ≤ (constantPool base op).bytes := by cases op <;> simp [constantPool]
      change (constantPool base op).base.toNat + (constantPool base op).bytes ≤ 2^64 at fit
      change (constantPool base op).base.toNat + 48 ≤ 2^64
      omega
    apply read_field_agree _ extent
    intro p inside
    apply pool op
    have size : 48 ≤ (constantPool base op).bytes := by cases op <;> simp [constantPool]
    change (constantPool base op).base.toNat ≤ p.toNat ∧ p.toNat < (constantPool base op).base.toNat+48 at inside
    change (constantPool base op).base.toNat ≤ p.toNat ∧ p.toNat < (constantPool base op).base.toNat+(constantPool base op).bytes
    omega
  · rw [← c.inverseMatches]
    apply read64_eq_of_cells
    intro j
    apply pool .mul
    rw [show 48#64 = BitVec.ofNat 64 48 by rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.poolValid .mul) _ (by change 48+j.val < 56; have := j.isLt; omega)

theorem capture_run {base : Word} (c : Invocation base) :
    ∃ trace, Crypto.Poly1305.ARM64.Replay (Image.wrapper.program base) c.cpu capture trace (captured c.cpu) ∧
      LinkedExecution base c.cpu trace (captured c.cpu) ∧ AtWrapper base c.cpu (captured c.cpu) 44 := by
  have facts := capture_spec c
  have initialPC : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have running := facts.live.trans c.live
  obtain ⟨trace, walked⟩ := fragment_replay local_sites.1 initialPC (c.code .wrapper) running
  have allowed := checkStraightLine_permitted local_sites.1
  have pc : (captured c.cpu).pc = base + BitVec.ofNat 64 44 := by rw [facts.pc, c.pc]
  exact ⟨trace, walked, replay_linked (routine := .wrapper) walked allowed,
    ⟨facts.pointers, pc, running, loaded_after_replay walked allowed c.code, capture_context c⟩⟩

end Crypto.BlsG1Add.Standard.ARM64
