import Proofs.BlsFp2MulFp.ARMRunSite

namespace Crypto.BlsFp2MulFp.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp2Mul (fieldValue fieldRegion coefficientAddress coeff_inside coeff_valid read_field_agree)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_canRead writeWords_perm writeWords_outside)

def afterLow (s : Arm64.State) := resultState .low (captured s)
def afterBody (s : Arm64.State) := resultState .high (afterLow s)

theorem capture_outside {base : Word} (c : Invocation base) (q : Word) (outside : ¬ (saveRegion c.cpu).Contains q) :
    (captured c.cpu).mem.cells q = c.cpu.mem.cells q := by
  have apart := caller_outside_delta _ (save_valid c) q outside
  rw [frame_eq] at apart
  rw [(captured_facts c).memory, frameMem]
  exact writeWords_outside _ _ _ _ _ apart

private theorem capture_context {base : Word} (c : Invocation base) : Context base c.cpu (captured c.cpu) := by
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

theorem capture_inputs {base : Word} (c : Invocation base) :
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

theorem capture_scalar {base : Word} (c : Invocation base) :
    readWords (captured c.cpu).mem (layout c.cpu).scalar = readWords c.cpu.mem (layout c.cpu).scalar := by
  apply read_field_agree _ c.scalarValid
  intro p hit
  exact capture_outside c p (fun q => c.stackScalar p ⟨saved_inside c p q, hit⟩)

structure Body {base : Word} (c : Invocation base) where
  low : Stage c .low (captured c.cpu) (afterLow c.cpu)
  high : Stage c .high (afterLow c.cpu) (afterBody c.cpu)

structure BodyRun (base : Word) (s : Arm64.State) (events : List InstructionObservation) : Prop where
  spec : ∃ head a b,
    Replay (Image.wrapper.program base) s capture head (captured s) ∧
    SiteRun base .low (captured s) a ∧ SiteRun base .high (afterLow s) b ∧ events = (head ++ a) ++ b

set_option maxRecDepth 19000 in
set_option maxHeartbeats 6500000 in
theorem run_body {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution base c.cpu events (afterBody c.cpu) ∧ Nonempty (Body c) ∧ BodyRun base c.cpu events := by
  have enter := captured_facts c
  have running : (captured c.cpu).status = .Running := enter.live.trans c.live
  have start : c.cpu.pc = base + BitVec.ofNat 64 0 := by simp [c.pc]
  obtain ⟨_, frame⟩ := fragment_replay wrapper_fragments.1 start (c.map .wrapper) running
  have allowed := checkStraightLine_permitted wrapper_fragments.1
  have path := replay_linked (routine := .wrapper) frame allowed
  have loaded : ImagesLoaded base (captured c.cpu) := loaded_after_replay frame allowed c.map
  have canLow : fieldValue (captured c.cpu).mem (layout c.cpu).scalar < modulus := by
    unfold fieldValue
    rw [capture_scalar c]
    exact c.scalarCanonical
  have startLow : (captured c.cpu).pc = base + BitVec.ofNat 64 (setupOffset .low) := by rw [enter.pc, c.pc]; rfl
  obtain ⟨_, a, ⟨low⟩, lowTrace⟩ := one_stage c .low enter.pointers startLow running loaded (capture_context c) canLow
  have canHigh : fieldValue (afterLow c.cpu).mem (layout c.cpu).scalar < modulus := by
    unfold afterLow
    rw [keep_scalar (layout_valid c) low.scalar]
    exact canLow
  obtain ⟨_, b, ⟨high⟩, highTrace⟩ := one_stage c .high low.pointers low.pc low.live low.loaded low.context canHigh
  exact ⟨_, (path.append a).append b, ⟨⟨low, high⟩⟩, ⟨_, _, _, frame, lowTrace, highTrace, rfl⟩⟩

theorem body_value {base : Word} (c : Invocation base) (body : Body c) :
    (Crypto.BlsFp2Mul.coeffs (afterBody c.cpu).mem (layout c.cpu).output).values =
      reference (Crypto.BlsFp2Mul.coeffs c.cpu.mem (layout c.cpu).input).bytes
        (readWords c.cpu.mem (layout c.cpu).scalar).bytes := by
  have value := stored (layout_valid c) body.low.scalar body.high.scalar
  rw [capture_inputs c, capture_scalar c] at value
  exact value

end Crypto.BlsFp2MulFp.ARM64
