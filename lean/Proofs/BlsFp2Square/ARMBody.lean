import Proofs.BlsFp2Square.ARMRunSite
import Proofs.BlsFp2Square.Readiness

namespace Crypto.BlsFp2Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp2Mul (fieldValue fieldRegion coefficientAddress coeff_inside coeff_valid read_field_agree)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_canRead writeWords_perm writeWords_outside)

def afterSum (s : Arm64.State) := resultState .sum (captured s)
def afterDifference (s : Arm64.State) := resultState .difference (afterSum s)
def afterCross (s : Arm64.State) := resultState .cross (afterDifference s)
def afterReal (s : Arm64.State) := resultState .real (afterCross s)
def afterBody (s : Arm64.State) := resultState .imaginary (afterReal s)

theorem capture_outside {base : Word} (c : LocalInvocation base) (q : Word) (outside : ¬ (saveRegion c.cpu).Contains q) :
    (captured c.cpu).mem.cells q = c.cpu.mem.cells q := by
  have apart := caller_outside_delta _ (save_valid c) q outside
  rw [frame_eq] at apart
  rw [(captured_facts c).memory, frameMem]
  exact writeWords_outside _ _ _ _ _ apart

private theorem capture_context {base : Word} (c : LocalInvocation base) : Context base c.cpu (captured c.cpu) := by
  have aside (p : Word) (inPool : (constants base).Contains p) : ¬(saveRegion c.cpu).Contains p :=
    fun hit => c.stackPool p ⟨saved_inside c p hit, inPool⟩
  have policy : (fieldRegion (constants base).base).Valid := by
    have valid := c.poolValid
    change (constants base).base.toNat + 56 ≤ 2^64 at valid
    change (constants base).base.toNat + 48 ≤ 2^64
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    rw [(captured_facts c).memory, frameMem, writeWords_perm]
  · intro p n allowed
    rw [(captured_facts c).memory, frameMem]
    exact writeWords_canRead _ _ _ _ _ _ allowed
  · rw [← c.modulus]
    apply read_field_agree _ policy
    intro p hit
    apply capture_outside c p
    apply aside p
    change (constants base).base.toNat ≤ p.toNat ∧ p.toNat < (constants base).base.toNat + 48 at hit
    change (constants base).base.toNat ≤ p.toNat ∧ p.toNat < (constants base).base.toNat + 56
    exact ⟨hit.1, by have := hit.2; omega⟩
  · rw [← c.inverse]
    apply read64_eq_of_cells _
    intro i
    apply capture_outside c
    apply aside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.poolValid _ (by change _ < 56; have := i.isLt; omega)

theorem capture_inputs {base : Word} (c : LocalInvocation base) :
    Crypto.BlsFp2Mul.coeffs (captured c.cpu).mem (layout c.cpu).input =
      Crypto.BlsFp2Mul.coeffs c.cpu.mem (layout c.cpu).input := by
  have reads (i : Fin 2) :
      readWords (captured c.cpu).mem (coefficientAddress (layout c.cpu).input i) =
        readWords c.cpu.mem (coefficientAddress (layout c.cpu).input i) := by
    apply read_field_agree _ (coeff_valid _ c.inputValid i)
    intro p hit
    exact capture_outside c p (fun q => c.stackInput p ⟨saved_inside c p q, coeff_inside _ c.inputValid i p hit⟩)
  have low := reads 0
  change readWords (captured c.cpu).mem ((layout c.cpu).input + 0#64) =
    readWords c.cpu.mem ((layout c.cpu).input + 0#64) at low
  rw [BitVec.add_zero] at low
  exact congrArg₂ Crypto.BlsFp2Add.Coefficients.mk low (reads 1)

structure Body {base : Word} (c : LocalInvocation base) where
  sum : Stage c .sum (captured c.cpu) (afterSum c.cpu)
  difference : Stage c .difference (afterSum c.cpu) (afterDifference c.cpu)
  cross : Stage c .cross (afterDifference c.cpu) (afterCross c.cpu)
  real : Stage c .real (afterCross c.cpu) (afterReal c.cpu)
  imaginary : Stage c .imaginary (afterReal c.cpu) (afterBody c.cpu)

structure BodyRun (base : Word) (s : Arm64.State) (events : List InstructionObservation) : Prop where
  spec : ∃ head a b d e f,
    Replay (Image.wrapper.program base) s capture head (captured s) ∧
    SiteRun base .sum (captured s) a ∧ SiteRun base .difference (afterSum s) b ∧
    SiteRun base .cross (afterDifference s) d ∧ SiteRun base .real (afterCross s) e ∧
    SiteRun base .imaginary (afterReal s) f ∧ events = ((((head ++ a) ++ b) ++ d) ++ e) ++ f

set_option maxRecDepth 19000 in
set_option maxHeartbeats 6500000 in
theorem run_body {base : Word} (c : LocalInvocation base) :
    ∃ events, LinkedExecution base c.cpu events (afterBody c.cpu) ∧ Nonempty (Body c) ∧ BodyRun base c.cpu events := by
  have enter := captured_facts c
  have running : (captured c.cpu).status = .Running := enter.live.trans c.live
  have start : c.cpu.pc = base + BitVec.ofNat 64 0 := by simp [c.pc]
  obtain ⟨_, frame⟩ := fragment_replay wrapper_fragments.1 start (c.map .wrapper) running
  have allowed := checkStraightLine_permitted wrapper_fragments.1
  have path := replay_linked (routine := .wrapper) frame allowed
  have loaded : ImagesLoaded base (captured c.cpu) := loaded_after_replay frame allowed c.map
  have numeric := c.inputCanonical
  rw [← capture_inputs c] at numeric
  have canSum := initial_ready (layout c.cpu) (captured c.cpu).mem numeric
  have startSum : (captured c.cpu).pc = base + BitVec.ofNat 64 (setupOffset .sum) := by rw [enter.pc, c.pc]; rfl
  obtain ⟨_, a, ⟨sum⟩, sumTrace⟩ := one_stage c .sum enter.pointers startSum running loaded (capture_context c) canSum.1 canSum.2
  have good := layout_valid c
  have canDiff := difference_ready good canSum sum.scalar
  obtain ⟨_, b, ⟨difference⟩, differenceTrace⟩ := one_stage c .difference sum.pointers sum.pc sum.live sum.loaded sum.context canDiff.1 canDiff.2
  have canCross := cross_ready good canDiff difference.scalar
  obtain ⟨_, d, ⟨cross⟩, crossTrace⟩ := one_stage c .cross difference.pointers difference.pc difference.live difference.loaded difference.context canCross.1 canCross.2
  have canReal := real_ready good sum.scalar difference.scalar cross.scalar
  obtain ⟨_, e, ⟨real⟩, realTrace⟩ := one_stage c .real cross.pointers cross.pc cross.live cross.loaded cross.context canReal.1 canReal.2
  have canImag := imaginary_ready good cross.scalar real.scalar
  obtain ⟨_, f, ⟨imaginary⟩, imaginaryTrace⟩ := one_stage c .imaginary real.pointers real.pc real.live real.loaded real.context canImag.1 canImag.2
  exact ⟨_, ((((path.append a).append b).append d).append e).append f,
    ⟨⟨sum, difference, cross, real, imaginary⟩⟩,
    ⟨_, _, _, _, _, _, frame, sumTrace, differenceTrace, crossTrace, realTrace, imaginaryTrace, rfl⟩⟩

theorem body_value {base : Word} (c : LocalInvocation base) (body : Body c) :
    (Crypto.BlsFp2Mul.coeffs (afterBody c.cpu).mem (layout c.cpu).output).values =
      reference (Crypto.BlsFp2Mul.coeffs c.cpu.mem (layout c.cpu).input).bytes := by
  have bounds := c.inputCanonical
  rw [← capture_inputs c] at bounds
  have value := square_stored (layout_valid c) body.sum.scalar body.difference.scalar body.cross.scalar
    body.real.scalar body.imaginary.scalar bounds.2
  rw [capture_inputs c] at value
  exact value

end Crypto.BlsFp2Square.ARM64
