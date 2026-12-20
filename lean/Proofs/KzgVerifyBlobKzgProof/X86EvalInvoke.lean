import Proofs.KzgVerifyBlobKzgProof.X86EvalSite
import Proofs.KzgVerifyBlobKzgProof.X86CalcPair
import Proofs.KzgVerifyBlobKzgProof.EvalLayout

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}


open Wrapper.Follow
variable {c : Calculation}
open Crypto.Kzg.Evaluate.X86_64 (blobContext BlobEvalSite BlobRun layoutAt request)
variable {child other : Authority}

variable (p : Entry l v base fast auth a) (h : CalcLaunch l v base fast a s .evaluate) (site : BlobEvalSite (target .evaluate fast base) s fast child) (aligned : (stack a).sp.toNat % 16 = 8)

theorem CalcLaunch.evalRequest (h : CalcLaunch l v base fast a s .evaluate) : request s = l.eval := by
  unfold request Layout.eval
  rw [h.actual.2.1,h.actual.2.2.1,h.actual.1,h.actual.2.2.2]

theorem CalcLaunch.evalLayout (p : Entry l v base fast auth a) (h : CalcLaunch l v base fast a s .evaluate)
    (aligned : (stack a).sp.toNat % 16 = 8) : Evaluate.Layout (request s) (layoutAt s) := by
  rw [h.evalRequest]
  refine eval_layout p.inputs ⟨p.inputs.valid,h.step.room⟩ h.sp (by change 520 ≤ 3752;decide)
    (by change 64 + 48 ≤ 120;decide) ?_
    (by change (120 - 48) % 8 = 0;decide)
  change (s.regs.get .rsp - 120#64).toNat % 16 = 0
  rw [h.sp]
  change (a.regs.get .rsp).toNat % 16 = 8 at aligned
  change ((a.regs.get .rsp - 56#64 - 8#64) - 120#64).toNat % 16 = 0
  rw [BitVec.sub_sub,BitVec.sub_sub,BitVec.toNat_sub]
  change (2^64 - 184 + (a.regs.get .rsp).toNat) % 2^64 % 16 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  omega

theorem eval_resources (p : Entry l v base fast auth a) (h : CalcLaunch l v base fast a s .evaluate)
    (site : BlobEvalSite (target .evaluate fast base) s fast child) (aligned : (stack a).sp.toNat % 16 = 8) :
    Crypto.Kzg.Evaluate.X86_64.Resources (blobContext (target .evaluate fast base) s fast child) := by
  have input : (request s).Canonical (memory s) := by
    rw [h.evalRequest]
    exact h.polynomial.inputs (h.z rfl)
  have layout := h.evalLayout p aligned
  exact ⟨site.install.ready layout,h.live,
    site.install.inputs input,site.domain,site.link,site.rights,site.separate⟩

open Crypto.Kzg.Evaluate.X86_64 (factorCost termCost powerCost finalCost)

noncomputable def evalLimit (adx : Bool) : Nat :=
  let batch := 7 + (BatchInverse.X86_64.bodyBound 4096 + 16)
  let loops := 4096 * (factorCost + 5) + batch + 11 + 4096 * termCost
  let core := 4096 * 64 + (loops + 7 + (7 + powerCost) + finalCost)
  25 + Domain.Qualified.X86_64.stepBound (if adx then .sha else .baseline) + (2 + core + 16)

#print axioms CalcLaunch.evalRequest
#print axioms CalcLaunch.evalLayout
#print axioms eval_resources

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
