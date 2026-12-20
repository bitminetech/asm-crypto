import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceGates

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)

open Crypto.Kzg.BatchImages.ARM64 (reportShort)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)

open Records (Context)

def exitPart (short : Bool) : Part := if short then .short else .bad
def code (short : Bool) : BitVec 64 := if short then 1 else 15
def report (short : Bool) : List Instr :=
  [if short then reportShort else Crypto.Kzg.BatchImages.ARM64.Lengths.report]

theorem block_exit (short : Bool) : block (exitPart short) = report short ++ leave .blob := by
  cases short <;> rfl

structure Early (ctx : Context) (short : Bool) (s : State) : Prop extends Step ctx (exitPart short) s where
  live : s.status = .Running
  read : Reject.Readable s

#print axioms block_exit


structure Returned (short : Bool) (s t : State) : Prop where
  status : t.readReg64 .x0 = code short
  live : t.status = .Running
  stack : t.sp = frameBase .blob s + 96#64
  pc : t.pc = s.mem.read64 (frameBase .blob s + 8#64)
  mem : t.mem = s.mem
  saved : ∀ j : Fin 12, t.readReg64 (savedRegister j.val) =
    s.mem.read64 (frameBase .blob s + BitVec.ofNat 64 (8 * j.val))

variable {short : Bool} {ctx : Context} {s t : State}

theorem Early.result (h : Early ctx short s) : Returned short s (cpu (exitPart short) s) := by
  have done := leave_effect .blob (runDecoded (report short) s) (by cases short <;> exact h.read.1) (by cases short <;> exact h.read.2)
  unfold cpu
  rw [block_exit]
  rw [run_append]
  obtain ⟨val,live,sp,pc,mem,slots⟩ := done
  cases short <;> exact ⟨val,live.trans h.live,sp,pc,mem,slots⟩

theorem Early.run (h : Early ctx short s) :
    LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s
      (log (exitPart short) s) (cpu (exitPart short) s) :=
  h.toStep.run h.result.live

theorem log_eq (short : Bool) (s : State) (read : Reject.Readable s) :
    log (exitPart short) s = ⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩ ::
      ⟨s.pc+4#64,s.pc+4#64+4#64,s.sp,frameBase .blob s,[]⟩ ::
      Crypto.HMACSHA256.ARM64.frameReturnEvents (s.pc+4#64+4#64) (frameBase .blob s) 96#64
        (s.mem.read64 (frameBase .blob s + 8#64)) := by
  rw [log,block_exit,decodedEvents_append,Reject.return_events (runDecoded (report short) s) (by cases short <;> exact read)]
  cases short <;> rfl

theorem Early.trace (h : Early ctx short s) (g : Early ctx short t) (sp : s.sp = t.sp)
    (ret : s.mem.read64 (frameBase .blob s + 8#64) = t.mem.read64 (frameBase .blob t + 8#64)) :
    log (exitPart short) s = log (exitPart short) t := by
  have base : frameBase .blob s = frameBase .blob t := by simp [frameBase,sp]
  rw [log_eq short s h.read,log_eq short t g.read,h.pc,g.pc,ret,base,sp]

#print axioms log_eq
#print axioms Early.result
#print axioms Early.run
#print axioms Early.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
