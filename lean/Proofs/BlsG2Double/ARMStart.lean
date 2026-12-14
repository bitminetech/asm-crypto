import Proofs.BlsG2Double.ARMPlanRun

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG2Double.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_perm writeWords_canRead writeWords_outside read64_eq_of_cells)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

def savedRegion (s : Arm64.State) : Region := ⟨s.sp-32#64, 32⟩

theorem saved_slice (s : Arm64.State) : savedRegion s = slice (stackRegion s) 864 32 := by
  unfold savedRegion slice stackRegion
  congr 1
  bv_omega

theorem saved_valid {base : Word} (c : Invocation base) : (savedRegion c.cpu).Valid := by
  rw [saved_slice]
  exact slice_valid _ _ _ c.stackValid (by change 896 ≤ 896; decide) (by decide)

theorem saved_inside {base : Word} (c : Invocation base) (p : Word) :
    (savedRegion c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  rw [saved_slice]
  exact slice_inside _ _ _ c.stackValid (by change 896 ≤ 896; decide) (by decide) p

theorem frame_writable {base : Word} (c : Invocation base) (i : Fin 4) :
    c.cpu.mem.canWrite (c.cpu.sp - 32#64 + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true := by
  exact caller_region_write _ _ (saved_valid c) (fun p hit => c.writeStack p (saved_inside c p hit)) _ _
    (by change _ ≤ 32; have := i.isLt; omega)

private theorem save_aligned (sp : Word) (h : sp &&& 15#64 = 0#64) : (sp-32#64) &&& 15#64 = 0#64 := by
  exact aligned_sub sp 32#64 h (by decide +kernel)

theorem capture_spec {base : Word} (c : Invocation base) : Captured c.cpu (captured c.cpu) := by
  apply capture_effect _ c.aligned _ (frame_writable c)
  apply save_aligned
  exact beq_iff_eq.mp c.aligned

def savedReg (i : Nat) : Arm64.Reg :=
  if i = 0 then .x29 else if i = 1 then .lr else if i = 2 then .x19 else .x20

theorem saved_memory_formula (s : Arm64.State) :
    savedMemory s = writeWords s.mem (s.sp - 32#64) (fun i => s.readReg64 (savedReg i)) 4 := by
  simp (config := {decide := true}) only [savedMemory, writeWords, savedReg, if_pos, if_neg,
    show BitVec.ofNat 64 ((8 : Nat) * 0) = 0#64 from rfl, BitVec.add_zero]

theorem capture_outside {base : Word} (c : Invocation base) (p : Word)
    (outside : ¬(savedRegion c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [(capture_spec c).memory, saved_memory_formula]
  have away := caller_outside_delta _ (saved_valid c) p outside
  change 8 * 4 ≤ (p-(c.cpu.sp-32#64)).toNat at away
  exact writeWords_outside _ _ _ _ _ away

theorem capture_keeps_inputs {base : Word} (c : Invocation base) (i : Fin 3) :
    inputValue (layout c.cpu) (captured c.cpu).mem i = inputValue (layout c.cpu) c.cpu.mem i := by
  unfold inputValue
  apply congrArg Crypto.BlsFp2Add.Coefficients.values
  apply fp2_bytes_agree _ _ (inputSlot_valid (layout_valid c) i)
  intro p inside
  exact capture_outside c p
    (fun hit => c.stackSource p ⟨saved_inside c p hit, inputSlot_inside (layout_valid c) i p inside⟩)

theorem capture_run {base : Word} (c : Invocation base) :
    ∃ trace, Crypto.Poly1305.ARM64.Replay (Image.wrapper.program base) c.cpu capture trace (captured c.cpu) ∧
      LinkedExecution base c.cpu trace (captured c.cpu) ∧ AtWrapper base c.cpu (captured c.cpu) 24 := by
  have facts := capture_spec c
  have initialPC : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have running := facts.live.trans c.live
  obtain ⟨trace, walked⟩ := fragment_replay scalar_fragments.1 initialPC (c.code .wrapper) running
  have allowed := checkStraightLine_permitted scalar_fragments.1
  have pc : (captured c.cpu).pc = base + BitVec.ofNat 64 24 := by rw [facts.pc, c.pc]
  have path := replay_linked (routine := .wrapper) walked allowed
  have context : Context base c.cpu c.cpu := ⟨fun _ => rfl, fun _ _ h => h,
    c.modulusMatches, c.inverseMatches, c.squaredMatches, c.squareModuli, c.squareInverse⟩
  have kept := context.advance c path (fun p held => by
    apply capture_outside c p
    intro conflict
    rcases held with pool | square | ⟨operation, field⟩
    · exact c.stackPool p ⟨saved_inside c p conflict, pool⟩
    · exact c.stackSquared p ⟨saved_inside c p conflict, square⟩
    · exact c.stackSquarePool operation p ⟨saved_inside c p conflict, field⟩)
  exact ⟨trace, walked, path, ⟨facts.pointers, pc, running, path.keeps_code c.code, kept⟩⟩

end Crypto.BlsG2Double.ARM64
