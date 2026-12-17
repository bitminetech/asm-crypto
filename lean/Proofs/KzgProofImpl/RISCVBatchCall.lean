import Proofs.KzgProofImpl.RISCVAdmission
import Proofs.KzgEvaluate.RISCVIsolate

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Kzg.Evaluate.RISCV64 (masked masked_ready mask_inputs BatchRun)
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

variable {c : Context} {s t : CPU} {es : List (List Access)}

theorem Ready.link_aligned (h : Ready c s) (k : Site) : (link c.base k).toNat % 2 = 0 := by
  have := h.exec.align
  cases k <;> simp only [link,site,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

theorem AtBatch.resources (h : AtBatch c s)
    (canonicalData : (c.req.batch c.count).Canonical (view s))
    (lr : s.reg 1#5 = link c.base .batch) :
    BatchInverse.RISCV64.Resources (masked (nested c s)) := by
  refine ⟨masked_ready h.admission,trivial,?_,?_⟩
  · intro x hx
    change x ∈ (masked (nested c s)).req.inputs (view (masked (nested c s)).entry) at hx
    rw [mask_inputs,h.request] at hx
    exact canonicalData x hx
  · constructor
    apply Crypto.HMACSHA256.RISCV64.aligned_link
    change (s.reg 1#5).toNat % 2 = 0
    rw [lr]
    exact h.ready.link_aligned _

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
    change BatchInverse.RISCV64.Context.Path (nested c s) s es t at path
    change Replay (BatchInverse.RISCV64.images s.pc) s es t at path
    rw [h.pc] at path
    exact embed_batch path
  · rw [← h.request];exact a.result.output
  · exact fun p hp => eq p (mt (h.space.area.inside p) hp)

end Crypto.Kzg.ProofImpl.RISCV64
