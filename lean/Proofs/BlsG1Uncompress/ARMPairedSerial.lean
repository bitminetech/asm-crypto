import Proofs.BlsG1Uncompress.ARMSerial
import Proofs.BlsG1Uncompress.ARMHeaderRejectPair
import Proofs.BlsG1Uncompress.ARMInfinityPair
import Proofs.BlsG1Uncompress.ARMPairedRootReject
import Proofs.BlsG1Uncompress.ARMPairedFiniteFinish

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (toLE)

def pairedBound : Nat :=
  1533 + Crypto.BlsFpFromBytes.StandardARM64.stepBound + Crypto.BlsFpAdd.ARM64.Standard.standardCode.length +
    Crypto.BlsFpSqrt.ARM64.Standard.instructionBound + Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode.length

def PairedCompletes {base : Address} (a b : Invocation base) : Prop :=
  ∃ outA outB events, events.length ≤ pairedBound ∧
    LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
    SerialResult a outA ∧ SerialResult b outB

private theorem rejected {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {outA outB : State} {events : List Crypto.ARM64.Imported.InstructionObservation}
    (bound : events.length ≤ pairedBound) (runA : LinkedExecution (imageAt base) a.cpu events outA)
    (runB : LinkedExecution (imageAt base) b.cpu events outB)
    (badA : RejectedHeader a outA) (badB : RejectedHeader b outB)
    (refusal : reference (inputBytes a.cpu) = none) : PairedCompletes a b := by
  have other : reference (inputBytes b.cpu) = none := by rw [← same.encoding]; exact refusal
  exact ⟨outA, outB, events, bound, runA, runB, serial_rejected badA refusal, serial_rejected badB other⟩

private theorem accepted_finite {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {outA outB : State} {events : List Crypto.ARM64.Imported.InstructionObservation}
    {x : Crypto.BlsFpNeg.FieldElement} {root : Nat}
    (bound : events.length ≤ pairedBound) (runA : LinkedExecution (imageAt base) a.cpu events outA)
    (runB : LinkedExecution (imageAt base) b.cpu events outB)
    (factA : FiniteResult a outA x root) (factB : FiniteResult b outB x root)
    (model : reference (inputBytes a.cpu) = some ⟨x, selectedY a.cpu root, toLE 48 (2 ^ 384 % modulus)⟩) :
    PairedCompletes a b := by
  have pointA : pointBytes a.cpu outA = ⟨x, selectedY a.cpu root, toLE 48 (2 ^ 384 % modulus)⟩ := by
    simp only [pointBytes, factA.xBytes, factA.yBytes, factA.zBytes]
  have pointB : pointBytes b.cpu outB = ⟨x, selectedY a.cpu root, toLE 48 (2 ^ 384 % modulus)⟩ := by
    simp only [pointBytes, factB.xBytes, factB.yBytes, factB.zBytes, selectedY, ← same_wire_header same]
  have refA : reference (inputBytes a.cpu) = some (pointBytes a.cpu outA) := pointA ▸ model
  have refB : reference (inputBytes b.cpu) = some (pointBytes b.cpu outB) := by
    rw [← same.encoding, pointB]; exact model
  exact ⟨outA, outB, events, bound, runA, runB,
    serial_accepted factA.value factA.pc factA.stack factA.saved factA.live factA.frame refA,
    serial_accepted factB.value factB.pc factB.stack factB.saved factB.live factB.frame refB⟩

private theorem extend_bound (n a b c d e f : Nat) (bound : n ≤ a + c) (smaller : a ≤ b) :
    n ≤ b + c + d + e + f := by omega

attribute [local irreducible] BlsFpFromBytes.reference rootReference reference clearedEncoding

set_option maxRecDepth 12000 in
private theorem paired_root_case {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {x : Crypto.BlsFpNeg.FieldElement} (parsed : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some x)
    (value : Option Nat) (root : rootReference x = value)
    (model : reference (inputBytes a.cpu) = value.map (fun y => ⟨x, selectedY a.cpu y, toLE 48 (2 ^ 384 % modulus)⟩)) :
    PairedCompletes a b := by
  cases value with
  | none =>
    have refusal : reference (inputBytes a.cpu) = none := by simpa only [Option.map_none] using model
    obtain ⟨outA, outB, trace, bound, runA, runB, badA, badB⟩ := paired_rejected_root a b same compressed finite parsed root
    exact rejected a b same (by unfold pairedBound; omega) runA runB badA badB refusal
  | some y =>
    have success : reference (inputBytes a.cpu) = some ⟨x, selectedY a.cpu y, toLE 48 (2 ^ 384 % modulus)⟩ := by
      simpa only [Option.map_some] using model
    obtain ⟨outA, outB, trace, bound, runA, runB, factA, factB⟩ := paired_accept_finite a b same compressed finite parsed root
    exact accepted_finite a b same bound runA runB factA factB success

private theorem option_cases {α β : Type} {Q : Prop}
    (value : Option α) (result : Option β) (decode : α → Option β)
    (matching : result = value.bind decode)
    (unavailable : value = none → result = none → Q)
    (available : ∀ x, value = some x → result = decode x → Q) : Q :=
  match value, matching, unavailable, available with
  | none, matching, unavailable, _ => unavailable rfl matching
  | some x, matching, _, available => available x rfl matching

private theorem reject_parse_case {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    (parsed : BlsFpFromBytes.reference (clearedEncoding a.cpu) = none)
    (refusal : reference (inputBytes a.cpu) = none) : PairedCompletes a b := by
  obtain ⟨outA, outB, trace, bound, runA, runB, badA, badB⟩ := paired_rejected_parse a b same compressed finite parsed
  exact rejected a b same (extend_bound _ 37 1533 _ _ _ _ bound (by decide)) runA runB badA badB refusal

private def decodeRoot (s : State) (x : Crypto.BlsFpNeg.FieldElement) : Option Crypto.BlsG1Neg.Point :=
  (rootReference x).map (fun y => ⟨x, selectedY s y, toLE 48 (2 ^ 384 % modulus)⟩)

private theorem paired_parse_case {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    (value : Option Crypto.BlsFpNeg.FieldElement) (parsed : BlsFpFromBytes.reference (clearedEncoding a.cpu) = value)
    (model : reference (inputBytes a.cpu) = value.bind (decodeRoot a.cpu)) : PairedCompletes a b :=
  option_cases value (reference (inputBytes a.cpu)) (decodeRoot a.cpu) model
    (fun empty refusal => reject_parse_case a b same compressed finite (parsed.trans empty) refusal)
    (fun x present matching => paired_root_case a b same compressed finite (parsed.trans present) _ rfl matching)

private theorem paired_finite {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false) :
    PairedCompletes a b := by
  have bits := wire_bits a.cpu
  have present : (inputBytes a.cpu)[0] &&& 0x80 ≠ 0 := fun h =>
    Bool.noConfusion (compressed.symm.trans (bits.1.mp h))
  exact paired_parse_case a b same compressed finite _ rfl (finite_reference a.cpu present (bits.2.1.mpr finite))

private theorem paired_infinity {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (infinity : (wireHeader a.cpu).getLsbD 6 = true) :
    PairedCompletes a b := by
  have bits := wire_bits a.cpu
  have present : (inputBytes a.cpu)[0] &&& 0x80 ≠ 0 := fun h =>
    Bool.noConfusion (compressed.symm.trans (bits.1.mp h))
  have nonfinite : (inputBytes a.cpu)[0] &&& 0x40 ≠ 0 := fun h =>
    Bool.noConfusion (infinity.symm.trans (bits.2.1.mp h))
  have model := (schedule_eq_reference (inputBytes a.cpu)).symm.trans (schedule_infinity _ present nonfinite)
  by_cases valid : validInfinity a.cpu
  · obtain ⟨outA, outB, trace, bound, runA, runB, factA, factB⟩ := paired_accepted_infinity a b same compressed infinity valid
    have ref := model.trans (if_pos ((wire_infinity a.cpu).mp valid))
    have pointA : pointBytes a.cpu outA = ⟨toLE 48 (2 ^ 384 % modulus), toLE 48 (2 ^ 384 % modulus), toLE 48 0⟩ := by
      simp only [pointBytes, factA.xBytes, factA.yBytes, factA.zBytes]
    have pointB : pointBytes b.cpu outB = ⟨toLE 48 (2 ^ 384 % modulus), toLE 48 (2 ^ 384 % modulus), toLE 48 0⟩ := by
      simp only [pointBytes, factB.xBytes, factB.yBytes, factB.zBytes]
    have refA : reference (inputBytes a.cpu) = some (pointBytes a.cpu outA) := pointA ▸ ref
    have refB : reference (inputBytes b.cpu) = some (pointBytes b.cpu outB) := by rw [← same.encoding, pointB]; exact ref
    exact ⟨outA, outB, trace, by unfold pairedBound; omega, runA, runB,
      serial_accepted factA.value factA.pc factA.stack factA.saved factA.live factA.frame refA,
      serial_accepted factB.value factB.pc factB.stack factB.saved factB.live factB.frame refB⟩
  · obtain ⟨outA, outB, trace, bound, runA, runB, badA, badB⟩ := paired_rejected_infinity a b same compressed infinity valid
    have refusal := model.trans (if_neg (fun h => valid ((wire_infinity a.cpu).mpr h)))
    exact rejected a b same (by unfold pairedBound; omega) runA runB badA badB refusal

theorem paired_serial {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    PairedCompletes a b := by
  by_cases compressed : (wireHeader a.cpu).getLsbD 7 = true
  · by_cases infinity : (wireHeader a.cpu).getLsbD 6 = true
    · exact paired_infinity a b same compressed infinity
    · exact paired_finite a b same compressed (Bool.eq_false_of_not_eq_true infinity)
  · have absent := Bool.eq_false_of_not_eq_true compressed
    obtain ⟨outA, outB, trace, bound, runA, runB, badA, badB⟩ := paired_invalid_header a b same absent
    have clear := (wire_bits a.cpu).1.mpr absent
    have refusal := (schedule_eq_reference (inputBytes a.cpu)).symm.trans (schedule_uncompressed _ clear)
    exact rejected a b same (by unfold pairedBound; omega) runA runB badA badB refusal

end Crypto.BlsG1Uncompress.ARM64
