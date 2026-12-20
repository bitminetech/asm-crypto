import Proofs.KzgVerifyBlobKzgProofBatch.Evaluation
import Proofs.KzgVerifyBlobKzgProof.RISCVEvalRun

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.Baseline (Authority)
open Crypto.Kzg.Evaluate.RISCV64
open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)

structure Site (base : BitVec 64) (r : BlobRow) (b : Blob) (c : Bytes48) (machine : Machine) (s : CPU) : Prop where
  valid : r.Valid
  inputs : r.Inputs b c s.mem
  pc : s.pc = base
  req : request s = r.evaluation
  room : 800 ≤ (s.reg 2#5).toNat
  aligned : (layoutAt s).low.toNat % 16 = 0
  away : (layoutAt s).area.Disjoint r.scratch
  site : BlobEvalSite base s machine

variable {base : BitVec 64} {r : BlobRow} {b : Blob} {c : Bytes48} {s t : CPU}
  {machine other : Machine}

theorem Site.resources (h : Site base r b c machine s) :
    Resources (blobContext base s) := by
  have input : (request s).Canonical s.mem := by rw [h.req]; exact h.inputs.canonical
  have layout : Evaluate.Layout (request s) (layoutAt s) := by
    rw [h.req]
    exact h.valid.evaluation_layout (stack_good s h.room) h.aligned
      (by change (208-112) % 8 = 0;decide) h.away
  exact ⟨h.site.install.ready layout,trivial,
    Crypto.Kzg.Evaluate.RISCV64.blob_inputs (Crypto.Kzg.Evaluate.RISCV64.blob_canonical (base := base) (cpu := s) _ input),h.site.link⟩

noncomputable def Site.invoke (h : Site base r b c machine s) : Caller base :=
  ⟨s,machine,h.pc,h.resources,h.site.separate,h.site.code,h.site.place,h.site.ram,
    h.site.board,h.site.state,h.site.image,h.site.domainPlace,h.site.reversalPlace,h.site.rootsPlace⟩

theorem Site.point (h : Site base r b c machine s) :
    (request s).atZ s.mem = computeChallenge b ⟨c⟩ := by
  rw [h.req]
  change FrInverse.decodeValue (BatchInverse.residue s.mem r.z.base) = _
  rw [h.inputs.z,FrInverse.decode_encodeValue]

open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64 view_mem)

theorem Site.publicPoint (h : Site base r b c machine s) :
    h.invoke.ctx.point = computeChallenge b ⟨c⟩ := by
  change (request s).atZ (blobContext base s).entry.mem = _
  simpa only [Evaluate.Request.atZ,residue,readLimbs,blobContext,restrictedCPU,view_mem,
    restricted_read64] using h.point

theorem Site.pair (h : Site base r b c machine s) (g : Site base r b c other t)
    (stack : s.reg 2#5 = t.reg 2#5)
    {parent : Crypto.Baseline.BorrowScope} {m n : Machine} {x y : CPU}
    (left right : Ambient parent) (tick : Nat)
    (ic : Included (sc s) parent) (jc : Included (sc t) parent)
    (ls : Live parent m s x) (lt : Live parent n t y) :
    ∃ u v es, RealizedEval h.invoke left tick m x es u ∧ RealizedEval g.invoke right tick n y es v ∧
      List.length es ≤ instructionBound h.invoke.ctx := by
  have frame : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,stack]
  have req := h.req.trans g.req.symm
  have same : SameCaller h.invoke g.invoke :=
    ⟨⟨h.pc.trans g.pc.symm,frame,req⟩,h.publicPoint.trans g.publicPoint.symm⟩
  exact eval_pair same left right tick ic jc ls lt


#print axioms Site.resources
#print axioms Site.point
#print axioms Site.pair

theorem Site.value (h : Site base r b c machine s) {es} (run : BlobRun h.invoke t es) :
    t.pc = s.reg 1#5 ∧ t.reg 10#5 = 0#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    EthLib.Cryptography.Kzg.blobToPolynomial b = .ok (r.evaluation.polynomial s.mem).toArray ∧
    EthLib.Cryptography.Kzg.evaluatePolynomialInEvaluationForm (r.evaluation.polynomial s.mem).toArray
      (computeChallenge b ⟨c⟩) = .ok (r.evaluation.answer s.mem) ∧
    BatchInverse.residue t.mem r.y.base = FrInverse.encodeValue (r.evaluation.answer s.mem) := by
  refine ⟨run.result.pc,run.result.status,run.result.stack,h.inputs.polynomial,h.inputs.answer,?_⟩
  change BatchInverse.residue t.mem r.evaluation.result = _
  rw [← h.req]
  exact run.result.output

#print axioms Site.value
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation
