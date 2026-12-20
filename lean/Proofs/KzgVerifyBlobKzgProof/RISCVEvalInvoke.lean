import Proofs.KzgVerifyBlobKzgProof.RISCVEvalSite
import Proofs.KzgVerifyBlobKzgProof.RISCVCalcPair
import Proofs.KzgVerifyBlobKzgProof.EvalLayout

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}


open Wrapper.Follow
variable {c : Calculation}
open Crypto.Kzg.Evaluate.RISCV64 (blobContext BlobEvalSite BlobRun layoutAt request)
open Crypto.RISCV64.SailPort (Machine)
variable {machine second : Machine}

variable (p : Entry l v base a) (h : CalcLaunch l v base a s .evaluate) (site : BlobEvalSite (base + BitVec.ofInt 64 (delta .evaluate)) s machine) (aligned : (stack a).sp.toNat % 16 = 0)

theorem CalcLaunch.evalRequest (h : CalcLaunch l v base a s .evaluate) : request s = l.eval := by
  unfold request Layout.eval
  change Evaluate.Request.mk (s.reg 10) (s.reg 11) (s.reg 12) (s.reg 13) = _
  rw [h.actual.2.1,h.actual.2.2.1,h.actual.1,h.actual.2.2.2]

theorem CalcLaunch.evalLayout (p : Entry l v base a) (h : CalcLaunch l v base a s .evaluate)
    (aligned : (stack a).sp.toNat % 16 = 0) : Evaluate.Layout (request s) (layoutAt s) := by
  rw [h.evalRequest]
  refine eval_layout p.inputs ⟨p.inputs.valid,h.step.room⟩ h.sp (by change 800 ≤ 4064;decide)
    (by change 64 + 112 ≤ 208;decide) ?_
    (by change (208 - 112) % 8 = 0;decide)
  change (s.reg 2#5 - 208#64).toNat % 16 = 0
  rw [h.sp]
  change (a.reg 2#5).toNat % 16 = 0 at aligned
  change ((a.reg 2#5 - 112#64 - 0#64) - 208#64).toNat % 16 = 0
  rw [BitVec.sub_sub,BitVec.sub_sub,BitVec.toNat_sub]
  change (2^64 - 320 + (a.reg 2#5).toNat) % 2^64 % 16 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  omega

theorem eval_resources (p : Entry l v base a) (h : CalcLaunch l v base a s .evaluate)
    (site : BlobEvalSite (base + BitVec.ofInt 64 (delta .evaluate)) s machine) (aligned : (stack a).sp.toNat % 16 = 0) :
    Crypto.Kzg.Evaluate.RISCV64.Resources (blobContext (base + BitVec.ofInt 64 (delta .evaluate)) s) := by
  have input : (request s).Canonical (memory s) := by
    rw [h.evalRequest]
    exact h.polynomial.inputs (h.z rfl)
  have layout := h.evalLayout p aligned
  exact ⟨site.install.ready layout,trivial,
    Crypto.Kzg.Evaluate.RISCV64.blob_inputs (Crypto.Kzg.Evaluate.RISCV64.blob_canonical (base := (base + BitVec.ofInt 64 (delta .evaluate))) (cpu := s) _ input),site.link⟩

noncomputable def evalCall : Crypto.Kzg.Evaluate.RISCV64.Caller (base + BitVec.ofInt 64 (delta .evaluate)) :=
  ⟨s,machine,h.pc,eval_resources p h site aligned,site.separate,site.code,site.place,site.ram,
    site.board,site.state,site.image,site.domainPlace,site.reversalPlace,site.rootsPlace⟩

open Crypto.Kzg.Evaluate.RISCV64 (factorCost termCost powerCost finalCost)

noncomputable def evalLimit : Nat :=
  let batch := 7 + (BatchInverse.RISCV64.bodyBound 4096 + 16)
  let loops := 4096 * (factorCost + 5) + batch + 6 + 4096 * termCost
  let core := 4096 * 64 + (loops + 7 + (7 + powerCost) + finalCost)
  25 + Domain.Qualified.RISCV64.stepBound + (1 + core + 16)

#print axioms CalcLaunch.evalRequest
#print axioms CalcLaunch.evalLayout
#print axioms eval_resources

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
