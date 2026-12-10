import Proofs.BlsG1Uncompress.ARMPairedThroughRoot
import Proofs.BlsG1Uncompress.ARMPairedSign
import Proofs.BlsG1Uncompress.ARMThroughSign

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ChaCha20.ARM64 (execute)
open EthLib.Base.ByteOrder (ofLE_toLE toLE)

private theorem finish_sign {base : Address} (c : Invocation base) {pre out : State}
    {x : FieldElement} {root : Nat} (result : ThroughRoot base c.cpu pre x)
    (accepted : rootReference x = some root)
    (signed : SignOutcome base c.cpu (execute StatusSite.sqrt.branch pre) out)
    {events : List InstructionObservation}
    (call : LinkedExecution (imageAt base) (execute StatusSite.sqrt.branch pre) events out) :
    ThroughSign base c.cpu out x root := by
  have branch := test_status .sqrt result.cursor result.context
  have mem := branch.2.2
  have same (p : Address) : (execute StatusSite.sqrt.branch pre).mem.cells p = pre.mem.cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) mem
  have context := result.context.advance branch.1 (fun p _ => same p) (fun p _ => same p)
  have bytes : (readWords (execute StatusSite.sqrt.branch pre).mem (yArea c.cpu).base).bytes = toLE 48 root := by
    rw [mem, result.yBytes root accepted]
  have keep (p : Address) (outside : ¬(frame c.cpu).Contains p) :
      out.mem.cells p = (execute StatusSite.sqrt.branch pre).mem.cells p :=
    signed.frame p (fun h => outside (local_inside c 816 320 (by decide) h))
      (fun h => outside (local_inside c 1328 8 (by decide) h))
  have final := context.advance call
    (fun p h => keep p (fun hit => c.separated p (.inr hit) (.inl h)))
    (fun p ⟨kind, h⟩ => keep p (fun hit => c.separated p (.inr hit) (.inr (.inr ⟨kind, h⟩))))
  refine ⟨signed.cursor, final, ?_, ?_, ?_, ?_, ?_⟩
  · rw [signed.value, bytes]
  · have words : readWords out.mem (xArea c.cpu).base = readWords pre.mem (xArea c.cpu).base := by
      apply words_of_same_cells (xArea c.cpu) (local_valid c 1136 48 (by decide)) (Nat.le_refl 48)
      intro p held
      exact (signed.frame p
        (fun h => local_disjoint c 816 320 1136 48 (by decide) (by decide) p ⟨h, held⟩)
        (fun h => local_disjoint c 1136 48 1328 8 (by decide) (by decide) p ⟨held, h⟩)).trans (same p)
    rw [words, result.xBytes]
  · have words : readWords out.mem (yArea c.cpu).base = readWords pre.mem (yArea c.cpu).base := by
      apply words_of_same_cells (yArea c.cpu) (local_valid c 1184 48 (by decide)) (Nat.le_refl 48)
      intro p held
      exact (signed.frame p
        (fun h => local_disjoint c 816 320 1184 48 (by decide) (by decide) p ⟨h, held⟩)
        (fun h => local_disjoint c 1184 48 1328 8 (by decide) (by decide) p ⟨held, h⟩)).trans (same p)
    rw [words, result.yBytes root accepted]
  · intro p held
    have unchanged := signed.frame p
      (fun h => local_disjoint c 816 320 1344 96 (by decide) (by decide) p ⟨h, held⟩)
      (fun h => local_disjoint c 1328 8 1344 96 (by decide) (by decide) p ⟨h, held⟩)
    exact unchanged.trans ((same p).trans (result.saved p held))
  · intro p outside
    exact (keep p outside).trans ((same p).trans (result.frame p outside))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem paired_through_sign {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {x : FieldElement} {root : Nat} (decoded : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some x)
    (accepted : rootReference x = some root) :
    ∃ outA outB events,
      events.length ≤ 1480 + Crypto.BlsFpFromBytes.StandardARM64.stepBound + Crypto.BlsFpAdd.ARM64.Standard.standardCode.length +
        Crypto.BlsFpSqrt.ARM64.Standard.instructionBound ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      ThroughSign base a.cpu outA x root ∧ ThroughSign base b.cpu outB x root := by
  obtain ⟨pa, pb, head, headBound, rootA, rootB, factA, factB⟩ :=
    paired_through_root a b same compressed finite decoded
  have statusA : pa.readReg64 .x0 = 0#64 := by rw [factA.status, accepted]; rfl
  have statusB : pb.readReg64 .x0 = 0#64 := by rw [factB.status, accepted]; rfl
  let sa := execute StatusSite.sqrt.branch pa
  let sb := execute StatusSite.sqrt.branch pb
  have ta := test_status .sqrt factA.cursor factA.context
  have tb := test_status .sqrt factB.cursor factB.context
  have ca : Cursor base a.cpu sa CallSite.sign.start := by simpa [StatusSite.target, statusA] using ta.2.1
  have cb : Cursor base b.cpu sb CallSite.sign.start := by simpa [StatusSite.target, statusB] using tb.2.1
  have ctxA := factA.context.advance ta.1 (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) ta.2.2)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) ta.2.2)
  have ctxB := factB.context.advance tb.1 (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) tb.2.2)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) tb.2.2)
  have ya : (readWords sa.mem (yArea a.cpu).base).bytes = toLE 48 root := by
    rw [ta.2.2, factA.yBytes root accepted]
  have yb : (readWords sb.mem (yArea b.cpu).base).bytes = toLE 48 root := by
    rw [tb.2.2, factB.yBytes root accepted]
  have canonicalA : (readWords sa.mem (yArea a.cpu).base).value < modulus := by
    have h := root_canonical accepted
    have fits : modulus < 256 ^ 48 := by decide +kernel
    rw [← ofLE_words, ya, ofLE_toLE, Nat.mod_eq_of_lt (h.trans fits)]; exact h
  have canonicalB : (readWords sb.mem (yArea b.cpu).base).value < modulus := by
    have h := root_canonical accepted
    have fits : modulus < 256 ^ 48 := by decide +kernel
    rw [← ofLE_words, yb, ofLE_toLE, Nat.mod_eq_of_lt (h.trans fits)]; exact h
  have eventSame : Crypto.ARM64.Imported.instructionObservation StatusSite.sqrt.branch pa =
      Crypto.ARM64.Imported.instructionObservation StatusSite.sqrt.branch pb := by
    rw [status_observation .sqrt factA.cursor factA.context, status_observation .sqrt factB.cursor factB.context,
      statusA, statusB, show workingStack a.cpu = workingStack b.cpu from congrArg (· - 304#64) same.stack]
  obtain ⟨outA, outB, tail, bound, signA, signB, resultA, resultB⟩ :=
    paired_sign_call a b ca cb ctxA ctxB same.stack canonicalA canonicalB
  refine ⟨outA, outB, _, ?_, (rootA.append ta.1).append signA,
    (rootB.append (eventSame.symm ▸ tb.1)).append signB,
    finish_sign a factA accepted resultA signA, finish_sign b factB accepted resultB signB⟩
  simp only [List.length_append, List.length_singleton]
  omega

end Crypto.BlsG1Uncompress.ARM64
