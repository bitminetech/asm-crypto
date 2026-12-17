import Proofs.KzgProofImpl.ARMAdmission
import Proofs.KzgEvaluate.ARMIsolate

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Kzg.Evaluate.ARM64 (masked masked_ready mask_inputs BatchRun)
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

variable {c : Context} {s t : State} {es : List (InstructionObservation)}

theorem Ready.link_aligned (h : Ready c s) (k : Site) : (link c.base k).toNat % 4 = 0 := by
  have := h.aligned
  cases k <;> simp only [link,site,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

theorem AtBatch.resources (h : AtBatch c s)
    (canonicalData : (c.req.batch c.count).Canonical (view s))
    (live : s.status = .Running) :
    BatchInverse.ARM64.Resources (masked (nested c s)) := by
  refine ⟨masked_ready h.admission,live,?_,?_⟩
  · intro x hx
    change x ∈ (masked (nested c s)).req.inputs (view (masked (nested c s)).entry) at hx
    rw [mask_inputs,h.request] at hx
    exact canonicalData x hx
  · constructor
    apply beq_iff_eq.mpr
    change s.sp &&& 15#64 = 0#64
    rw [h.sp]
    exact BatchInverse.ARM64.mask_of_aligned _ h.ready.layout.stack

theorem AtBatch.returned (h : AtBatch c s) (a : BatchRun (nested c s) t es) :
    c.Path s es t ∧ (c.req.batch c.count).outputs (view t) =
      BatchInverse.reference ((c.req.batch c.count).inputs (view s)) ∧
    Preserved c.req c.frame (view s) (view t) ∧
    (∀ p, ¬c.frame.callee.Contains p → ¬c.req.inverses.Contains p →
      (view t).cells p = (view s).cells p) := by
  have eq := a.stable
  rw [h.request] at eq
  refine ⟨?_,?_,h.ready.layout.batchEffect (p := c.count) h.space eq,?_⟩
  · have path := a.path
    change BatchInverse.ARM64.Context.Path (nested c s) s es t at path
    change LinkedExecution (BatchInverse.ARM64.imageAt s.pc) s es t at path
    rw [h.pc] at path
    exact embed_batch path
  · rw [← h.request];exact a.result.output
  · exact fun p hp => eq p (mt (h.space.area.inside p) hp)

end Crypto.Kzg.ProofImpl.ARM64
