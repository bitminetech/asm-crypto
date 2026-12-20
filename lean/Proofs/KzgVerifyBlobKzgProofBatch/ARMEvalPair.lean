import Proofs.KzgVerifyBlobKzgProofBatch.Evaluation
import Proofs.KzgVerifyBlobKzgProof.ARMEvalRun

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation
open Arm64 (State)
open Crypto.Baseline (Authority)
open Crypto.Kzg.Evaluate.ARM64
open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)

structure Site (base : BitVec 64) (r : BlobRow) (b : Blob) (c : Bytes48) (s : State) : Prop where
  valid : r.Valid
  inputs : r.Inputs b c s.mem
  pc : s.pc = base
  req : request s = r.evaluation
  room : 624 ≤ (s.sp).toNat
  aligned : (layoutAt s).low.toNat % 16 = 0
  away : (layoutAt s).area.Disjoint r.scratch
  live : s.status = .Running
  site : BlobEvalSite base s

variable {base : BitVec 64} {r : BlobRow} {b : Blob} {c : Bytes48} {s t : State}


theorem Site.resources (h : Site base r b c s) :
    Resources (blobContext base s) := by
  have input : (request s).Canonical s.mem := by rw [h.req]; exact h.inputs.canonical
  have layout : Evaluate.Layout (request s) (layoutAt s) := by
    rw [h.req]
    exact h.valid.evaluation_layout (stack_good s h.room) h.aligned
      (by change (160-96) % 8 = 0;decide) h.away
  exact ⟨h.site.install.ready layout,h.live,
    h.site.install.inputs (Crypto.Kzg.Evaluate.ARM64.blob_canonical (base := base) (cpu := s) _ input),h.site.domain⟩

noncomputable def Site.invoke (h : Site base r b c s) : Call base :=
  ⟨s,h.pc,h.site.disjoint,h.resources⟩

theorem Site.point (h : Site base r b c s) :
    (request s).atZ s.mem = computeChallenge b ⟨c⟩ := by
  rw [h.req]
  change FrInverse.decodeValue (BatchInverse.residue s.mem r.z.base) = _
  rw [h.inputs.z,FrInverse.decode_encodeValue]

theorem Site.pair (h : Site base r b c s) (g : Site base r b c t)
    (stack : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v es, BlobRun h.invoke u es ∧ BlobRun g.invoke v es ∧
      List.length es ≤ instructionBound ⟨h.invoke.localCPU⟩ := by
  have frame : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,stack]
  have req := h.req.trans g.req.symm
  exact eval_pair h.invoke g.invoke
    ⟨⟨h.pc.trans g.pc.symm,frame,req⟩,link,h.point.trans g.point.symm⟩


#print axioms Site.resources
#print axioms Site.point
#print axioms Site.pair

theorem Site.value (h : Site base r b c s) {es} (run : BlobRun h.invoke t es) :
    t.pc = s.readReg64 .lr ∧ t.readReg64 .x0 = 0#64 ∧
    t.sp = s.sp ∧
    EthLib.Cryptography.Kzg.blobToPolynomial b = .ok (r.evaluation.polynomial s.mem).toArray ∧
    EthLib.Cryptography.Kzg.evaluatePolynomialInEvaluationForm (r.evaluation.polynomial s.mem).toArray
      (computeChallenge b ⟨c⟩) = .ok (r.evaluation.answer s.mem) ∧
    BatchInverse.residue t.mem r.y.base = FrInverse.encodeValue (r.evaluation.answer s.mem) := by
  refine ⟨run.result.pc,run.result.status,run.result.stack,h.inputs.polynomial,h.inputs.answer,?_⟩
  change BatchInverse.residue t.mem r.evaluation.result = _
  rw [← h.req]
  exact run.result.output

#print axioms Site.value
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation
