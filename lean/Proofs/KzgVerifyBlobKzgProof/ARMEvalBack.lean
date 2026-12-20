import Proofs.KzgVerifyBlobKzgProof.ARMEvalPair
import Proofs.KzgVerifyBlobKzgProof.ARMHashBack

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

variable {events : List InstructionObservation}

theorem eval_registers (run : BlobRun (evalCall p h site aligned) t events) :
    Registers l (stack a) t false := by
  have sp : t.sp = (stack a).body := by
    exact run.result.stack.trans (h.sp.trans (BitVec.sub_zero _))
  exact ⟨sp,(run.result.saved 2).trans h.settings,(run.result.saved 3).trans h.blob,
    (run.result.saved 4).trans h.commitment,(run.result.saved 5).trans h.proof,(run.result.saved 7).trans h.valid,
    ⟨(run.result.saved 9).trans h.area,(run.result.saved 8).trans h.poly⟩,run.result.live⟩

theorem eval_back (run : BlobRun (evalCall p h site aligned) t events) :
    Before l v base fast a t .proof := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have step : Nested l (stack a) 624 (l.worker.slot .y) (memory s) (memory t) := by
    refine ⟨by change 624 ≤ 3952;decide,run.access,?_⟩
    intro x st temp out
    have no : ¬((layoutAt s).area.Contains x ∨ (request s).writable x) := by
      rw [h.evalRequest,Evaluate.Request.writable,dest]
      rintro (stackHit|tmp|y)
      · apply st
        change (Crypto.HMACSHA256.stackRegion (s.sp) 624).Contains x at stackHit
        rwa [h.sp] at stackHit
      · exact temp tmp
      · exact out y
    exact run.outside x no
  obtain ⟨trail,saved⟩ := step.output p.inputs w
  have y : Y l v (memory t) := by
    apply Y.of_eval h.polynomial (h.z rfl)
    rw [← h.evalRequest]
    exact run.result.output
  have f := Crypto.Kzg.Evaluate.ARM64.path_platform run.run
  exact ⟨run.result.pc.trans h.link,eval_registers p h site aligned run,
    ⟨h.step.room,h.step.trail.trans trail,h.step.saved.trans saved,
    h.step.fixed.trans ⟨f.regs 18#5 (by decide),BlsXmd.ARM64.vector_registers f.vectors,
      fun _ => f.vectors,f.fpsr,f.threadPointer⟩⟩,
    h.cm.same w (step.slot p.inputs w .commitment (w.worker.distinct (by decide))),
    (h.z rfl).same w (step.slot p.inputs w .z (w.worker.distinct (by decide))),y⟩

#print axioms eval_registers
#print axioms eval_back

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
