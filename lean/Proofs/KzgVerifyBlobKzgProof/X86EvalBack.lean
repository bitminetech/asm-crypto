import Proofs.KzgVerifyBlobKzgProof.X86EvalPair
import Proofs.KzgVerifyBlobKzgProof.X86HashBack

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

variable {events : List Event}

include h in
theorem eval_registers (run : BlobRun (blobContext (target .evaluate fast base) s fast child) t events) :
    Registers l (stack a) t false := by
  have sp : t.regs.get .rsp = (stack a).body := by
    refine run.result.stack.trans ?_
    change s.regs.get .rsp + 8#64 = _
    rw [h.sp]
    change (stack a).body - 8#64 + 8#64 = _
    bv_omega
  exact ⟨sp,(run.result.saved 0).trans h.settings,(run.result.saved 1).trans h.blob,
    (run.result.saved 2).trans h.commitment,(run.result.saved 3).trans h.proof,(run.result.saved 5).trans h.valid,
    (run.result.saved 4).trans h.poly,run.result.live⟩

include p h in
theorem eval_back (run : BlobRun (blobContext (target .evaluate fast base) s fast child) t events) :
    Before l v base a t .proof := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have step : Nested l (stack a) 520 (l.worker.slot .y) (memory s) (memory t) := by
    refine ⟨by change 520 ≤ 3752;decide,Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _,?_⟩
    intro x st temp out
    have no : ¬((layoutAt s).area.Contains x ∨ (request s).writable x) := by
      rw [h.evalRequest,Evaluate.Request.writable,dest]
      rintro (stackHit|tmp|y)
      · apply st
        change (Crypto.HMACSHA256.stackRegion (s.regs.get .rsp) 520).Contains x at stackHit
        rwa [h.sp] at stackHit
      · exact temp tmp
      · exact out y
    change some (none,t.mem.read x) = some (none,s.mem.read x)
    exact congrArg (fun b => some (none,b)) (run.outside x no)
  obtain ⟨trail,saved⟩ := step.output p.inputs w
  have y : Y l v (memory t) := by
    apply Y.of_eval h.polynomial (h.z rfl)
    rw [← h.evalRequest]
    exact run.result.output
  exact ⟨run.result.pc.trans h.link,eval_registers h run,
    ⟨h.step.room,h.step.trail.trans trail,h.step.saved.trans saved⟩,
    h.cm.same w (step.slot p.inputs w .commitment (w.worker.distinct (by decide))),
    (h.z rfl).same w (step.slot p.inputs w .z (w.worker.distinct (by decide))),y⟩

#print axioms eval_registers
#print axioms eval_back

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
