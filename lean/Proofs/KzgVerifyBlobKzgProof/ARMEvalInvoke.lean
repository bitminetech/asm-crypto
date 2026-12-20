import Proofs.KzgVerifyBlobKzgProof.ARMEvalSite
import Proofs.KzgVerifyBlobKzgProof.ARMCalcRun
import Proofs.KzgVerifyBlobKzgProof.EvalLayout

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}


open Wrapper.Follow
variable {c : Calculation}
open Crypto.Kzg.Evaluate.ARM64 (blobContext BlobEvalSite BlobRun layoutAt request)


variable (p : Entry l v base a) (h : CalcLaunch l v base fast a s .evaluate) (site : BlobEvalSite (base + BitVec.ofInt 64 (delta .evaluate)) s) (aligned : (stack a).sp.toNat % 16 = 0)

theorem CalcLaunch.evalRequest (h : CalcLaunch l v base fast a s .evaluate) : request s = l.eval := by
  unfold request Layout.eval
  rw [h.actual.2.1,h.actual.2.2.1,h.actual.1,h.actual.2.2.2]

theorem CalcLaunch.evalLayout (p : Entry l v base a) (h : CalcLaunch l v base fast a s .evaluate)
    (aligned : (stack a).sp.toNat % 16 = 0) : Evaluate.Layout (request s) (layoutAt s) := by
  rw [h.evalRequest]
  refine eval_layout p.inputs ⟨p.inputs.valid,h.step.room⟩ h.sp (by change 624 ≤ 3952;decide)
    (by change 64 + 96 ≤ 160;decide) ?_
    (by change (160 - 96) % 8 = 0;decide)
  change (s.sp - 160#64).toNat % 16 = 0
  rw [h.sp]
  change (a.sp).toNat % 16 = 0 at aligned
  change ((a.sp - 96#64 - 0#64) - 160#64).toNat % 16 = 0
  rw [BitVec.sub_sub,BitVec.sub_sub,BitVec.toNat_sub]
  change (2^64 - 256 + (a.sp).toNat) % 2^64 % 16 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  omega

theorem eval_resources (p : Entry l v base a) (h : CalcLaunch l v base fast a s .evaluate)
    (site : BlobEvalSite (base + BitVec.ofInt 64 (delta .evaluate)) s) (aligned : (stack a).sp.toNat % 16 = 0) :
    Crypto.Kzg.Evaluate.ARM64.Resources (blobContext (base + BitVec.ofInt 64 (delta .evaluate)) s) := by
  have input : (request s).Canonical (memory s) := by
    rw [h.evalRequest]
    exact h.polynomial.inputs (h.z rfl)
  have layout := h.evalLayout p aligned
  exact ⟨site.install.ready layout,h.live,
    site.install.inputs (Crypto.Kzg.Evaluate.ARM64.blob_canonical (base := (base + BitVec.ofInt 64 (delta .evaluate))) (cpu := s) _ input),site.domain⟩

noncomputable def evalCall : Crypto.Kzg.Evaluate.ARM64.Call (base + BitVec.ofInt 64 (delta .evaluate)) :=
  ⟨s,h.pc,site.disjoint,eval_resources p h site aligned⟩

open Crypto.Kzg.Evaluate.ARM64 (factorCost termCost powerCost finalCost)

noncomputable def evalLimit : Nat :=
  let batch := 7 + (BatchInverse.ARM64.bodyBound 4096 + 16)
  let loops := 4096 * (factorCost + 5) + batch + 6 + 4096 * termCost
  let core := 4096 * 64 + (loops + 7 + (7 + powerCost) + finalCost)
  25 + Domain.Qualified.ARM64.stepBound + (1 + core + 16)

#print axioms CalcLaunch.evalRequest
#print axioms CalcLaunch.evalLayout
#print axioms eval_resources

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
