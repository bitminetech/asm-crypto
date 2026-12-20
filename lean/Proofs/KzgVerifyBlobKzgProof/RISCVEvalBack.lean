import Proofs.KzgVerifyBlobKzgProof.RISCVEvalPair
import Proofs.KzgVerifyBlobKzgProof.RISCVHashBack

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

variable {events : List (List Access)}

theorem eval_registers (run : BlobRun (evalCall p h site aligned) t events) :
    Registers l (stack a) t false := by
  have sp : t.reg 2#5 = (stack a).body := by
    exact run.result.stack.trans (h.sp.trans (BitVec.sub_zero _))
  exact ⟨sp,(run.result.saved 2).trans h.settings,
    (run.result.saved 3).trans h.blob,
    (run.result.saved 4).trans h.commitment,
    (run.result.saved 5).trans h.proof,
    (run.result.saved 7).trans h.valid,
    ⟨(run.result.saved 9).trans h.area,
     (run.result.saved 8).trans h.poly⟩⟩

theorem eval_back (run : BlobRun (evalCall p h site aligned) t events) :
    Before l v base a t .proof := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have step : Nested l (stack a) 800 (l.worker.slot .y) (memory s) (memory t) := by
    refine ⟨by change 800 ≤ 4064;decide,run.access,?_⟩
    intro x st temp out
    have no : ¬((layoutAt s).area.Contains x ∨ (request s).writable x) := by
      rw [h.evalRequest,Evaluate.Request.writable,dest]
      rintro (stackHit|tmp|y)
      · apply st
        change (Crypto.HMACSHA256.stackRegion (s.reg 2#5) 800).Contains x at stackHit
        rwa [h.sp] at stackHit
      · exact temp tmp
      · exact out y
    exact run.outside x no
  obtain ⟨trail,saved⟩ := step.output p.inputs w
  have y : Y l v (memory t) := by
    apply Y.of_eval h.polynomial (h.z rfl)
    rw [← h.evalRequest]
    exact run.result.output
  exact ⟨run.result.pc.trans h.link,eval_registers p h site aligned run,
    ⟨h.step.room,h.step.trail.trans trail,h.step.saved.trans saved,
    ⟨(run.platform 3#5 (.inl rfl)).trans h.step.fixed.gp,
     (run.platform 4#5 (.inr rfl)).trans h.step.fixed.tp⟩⟩,
    h.cm.same w (step.slot p.inputs w .commitment (w.worker.distinct (by decide))),
    (h.z rfl).same w (step.slot p.inputs w .z (w.worker.distinct (by decide))),y⟩

#print axioms eval_registers
#print axioms eval_back

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
