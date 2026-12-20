import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceChecks

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.ARM64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchImages.ARM64 (start_effect captureArgs listCount save)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals)
open Crypto.HMACSHA256.ARM64 (enteredState)
open Crypto.BlsFp12Conjugate.ARM64 (move)

structure Save (ctx : Context) (s : State) : Prop extends Step ctx .save s where
  live : s.status = .Running
  aligned : s.spAligned = true
  savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : (frameMem s 96).canRead (s.readReg64 .x1 + 16) 8 = true

def captured (s : State) : Snapshot :=
  ⟨s.sp - 176#64,s.readReg64 .x0,
    s.readReg64 .x1,
    s.readReg64 .x2,
    s.readReg64 .x3,
    s.readReg64 .x4,
    s.readReg64 .x5,listCount s⟩

variable {ctx : Context} {s t : State}

theorem Save.result (h : Save ctx s) :
    let u := cpu .save s
    u.pc = ctx.base + 48#64 ∧ u.mem = frameMem s 96 ∧
      u.status = .Running ∧ snapshot u = captured s := by
  obtain ⟨live,pos,sp,mem,cfg,scratch,out,n⟩ := start_effect .blob s h.aligned h.savedAligned h.write (fun _ => h.read)
  rw [h.pc,BitVec.add_assoc] at pos
  refine ⟨pos,mem,live.trans h.live,?_⟩
  change snapshot (runDecoded (startCode .blob) s) = _
  have remain :
      let u := runDecoded (startCode .blob) s
      u.readReg64 .x1 = s.readReg64 .x1 ∧ u.readReg64 .x2 = s.readReg64 .x2 ∧
        u.readReg64 .x3 = s.readReg64 .x3 := by
    dsimp only [startCode]
    rw [run_append,save,enter_caller _ _ h.aligned h.savedAligned h.write]
    have read := h.read
    simp (config := {decide := true}) [captureArgs,runDecoded,move,execInstWithSvc,
      execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,
      State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.setPC,State.setMem,
      reserveLocals,enteredState,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,MemWidth.bytes,Memory.readSized] at read ⊢
    all_goals simp [read]
  unfold snapshot captured
  rw [Snapshot.mk.injEq]
  exact ⟨sp,cfg,remain.1,remain.2.1,remain.2.2,scratch,out,n⟩

theorem Save.run (h : Save ctx s) :
    LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (log .save s) (cpu .save s) :=
  h.toStep.run h.result.2.2.1

#print axioms Save.result
#print axioms Save.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
