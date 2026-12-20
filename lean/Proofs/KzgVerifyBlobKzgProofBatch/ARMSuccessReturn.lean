import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptLeg
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSuccessOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)

open Records (Context)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)

structure Start (ctx : Context) (s : State) : Prop where
  pc : s.pc = ctx.base + 1428#64
  profile : ctx.profile ∈ arm64ShaCalls
  code : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem
  live : s.status = .Running
  read : Reject.Readable s

structure Returned (s t : State) : Prop where
  status : t.readReg64 .x0 = 0
  live : t.status = .Running
  stack : t.sp = frameBase .blob s + 96#64
  pc : t.pc = s.mem.read64 (frameBase .blob s + 8#64)
  mem : t.mem = s.mem
  saved : ∀ j : Fin 12, t.readReg64 (savedRegister j.val) =
    s.mem.read64 (frameBase .blob s + BitVec.ofNat 64 (8 * j.val))

variable {ctx : Context} {s t : State}

theorem Start.result (h : Start ctx s) : Returned s (cpu s) := by
  have done := leave_effect .blob (runDecoded status s) h.read.1 h.read.2
  unfold cpu ops
  rw [run_append]
  obtain ⟨val,live,sp,pc,mem,slots⟩ := done
  exact ⟨val.trans (reported s).1,live.trans h.live,sp,pc,mem,slots⟩

theorem Start.run (h : Start ctx s) :
    LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (log s) (cpu s) :=
  PointArgs.sequence (p := ctx.profile) (start := 1428) (instructions := ops)
    (placed h.profile) h.pc h.code h.result.live

theorem log_eq (s : State) (read : Reject.Readable s) :
    log s = ⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩ ::
      ⟨s.pc+4#64,s.pc+4#64+4#64,s.sp,frameBase .blob s,[]⟩ ::
      Crypto.HMACSHA256.ARM64.frameReturnEvents (s.pc+4#64+4#64) (frameBase .blob s) 96#64
        (s.mem.read64 (frameBase .blob s + 8#64)) := by
  rw [log,ops,decodedEvents_append,Reject.return_events (runDecoded status s) read]
  rfl

theorem Start.trace (h : Start ctx s) (g : Start ctx t) (sp : s.sp = t.sp)
    (ret : s.mem.read64 (frameBase .blob s + 8#64) = t.mem.read64 (frameBase .blob t + 8#64)) :
    log s = log t := by
  have base : frameBase .blob s = frameBase .blob t := by simp [frameBase,sp]
  rw [log_eq s h.read,log_eq t g.read,h.pc,g.pc,ret,base,sp]

#print axioms log_eq
#print axioms Start.result
#print axioms Start.run
#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success
