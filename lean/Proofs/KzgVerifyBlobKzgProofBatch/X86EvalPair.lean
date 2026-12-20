import Proofs.KzgVerifyBlobKzgProofBatch.Evaluation
import Proofs.KzgVerifyBlobKzgProof.X86EvalRun

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Evaluation
open X86
open Crypto.Baseline (Authority)
open Crypto.Kzg.Evaluate.X86_64
open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)

structure Site (base : BitVec 64) (r : BlobRow) (b : Blob) (c : Bytes48) (adx : Bool) (auth : Authority) (s : Cpu) : Prop where
  valid : r.Valid
  inputs : r.Inputs b c (Crypto.X86_64.byteView s.mem)
  pc : s.rip = base
  req : request s = r.evaluation
  room : 520 ≤ (s.regs.get .rsp).toNat
  aligned : (layoutAt s).low.toNat % 16 = 0
  away : (layoutAt s).area.Disjoint r.scratch
  live : s.ms = none
  site : BlobEvalSite base s adx auth

variable {base : BitVec 64} {r : BlobRow} {b : Blob} {c : Bytes48} {s t : Cpu}
  {adx : Bool} {auth right : Authority}

theorem Site.resources (h : Site base r b c adx auth s) :
    Resources (blobContext base s adx auth) := by
  have input : (request s).Canonical (Crypto.X86_64.byteView s.mem) := by rw [h.req]; exact h.inputs.canonical
  have layout : Evaluate.Layout (request s) (layoutAt s) := by
    rw [h.req]
    exact h.valid.evaluation_layout (stack_good s h.room) h.aligned
      (by change (120-48) % 8 = 0;decide) h.away
  exact ⟨h.site.install.ready layout,h.live,
    h.site.install.inputs input,h.site.domain,h.site.link,h.site.rights,h.site.separate⟩

noncomputable def Site.invoke (_h : Site base r b c adx auth s) : Context :=
  blobContext base s adx auth

theorem Site.point (h : Site base r b c adx auth s) :
    (request s).atZ (Crypto.X86_64.byteView s.mem) = computeChallenge b ⟨c⟩ := by
  rw [h.req]
  change FrInverse.decodeValue (BatchInverse.residue (Crypto.X86_64.byteView s.mem) r.z.base) = _
  rw [h.inputs.z,FrInverse.decode_encodeValue]

theorem Site.pair (h : Site base r b c adx auth s) (g : Site base r b c adx right t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v es, BlobRun h.invoke u es ∧ BlobRun g.invoke v es ∧
      List.length es ≤ instructionBound h.invoke := by
  have frame : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,stack]
  have req := h.req.trans g.req.symm
  exact h.resources.eval_pair g.resources
    ⟨h.pc.trans g.pc.symm,frame,req,rfl⟩ (h.point.trans g.point.symm)

#print axioms Site.resources
#print axioms Site.point
#print axioms Site.pair

theorem Site.value (h : Site base r b c adx auth s) {es} (run : BlobRun h.invoke t es) :
    t.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ t.regs.get .rax = 0#64 ∧
    t.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    EthLib.Cryptography.Kzg.blobToPolynomial b = .ok (r.evaluation.polynomial (Crypto.X86_64.byteView s.mem)).toArray ∧
    EthLib.Cryptography.Kzg.evaluatePolynomialInEvaluationForm (r.evaluation.polynomial (Crypto.X86_64.byteView s.mem)).toArray
      (computeChallenge b ⟨c⟩) = .ok (r.evaluation.answer (Crypto.X86_64.byteView s.mem)) ∧
    BatchInverse.residue (Crypto.X86_64.byteView t.mem) r.y.base = FrInverse.encodeValue (r.evaluation.answer (Crypto.X86_64.byteView s.mem)) := by
  refine ⟨run.result.pc,run.result.status,run.result.stack,h.inputs.polynomial,h.inputs.answer,?_⟩
  change BatchInverse.residue (Crypto.X86_64.byteView t.mem) r.evaluation.result = _
  rw [← h.req]
  exact run.result.output

#print axioms Site.value
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Evaluation
