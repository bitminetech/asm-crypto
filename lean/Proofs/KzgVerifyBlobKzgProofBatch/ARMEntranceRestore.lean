import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceEntry

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3200000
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


open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

structure Restoration (s u : State) : Prop where
  stack : u.sp = s.sp
  pc : u.pc = s.readReg64 .lr
  mem : u.mem = frameMem s 96
  regs : ∀ j : Fin 12, u.readReg64 (savedRegister j.val) = s.readReg64 (savedRegister j.val)

theorem savedLink (s : State) :
    (frameMem s 96).read64 (s.sp - 96#64 + 8#64) = s.readReg64 .lr := by
  unfold frameMem
  exact writeWords_word _ _ _ 12 1 (by decide) (by decide)

theorem Save.restore {ctx : Context} {s u : State} (h : Save ctx s)
    (ret : Restored (cpu .save s) u) : Restoration s u := by
  obtain ⟨short,i,done,args,ram⟩ := ret
  have arg := args.trans h.preserves.args
  have mem := ram.trans h.preserves.mem
  have sp : i.sp = s.sp - 176#64 := congrArg Snapshot.stack arg
  have frame : frameBase .blob i = s.sp - 96#64 := by
    simp only [frameBase,sp]
    bv_omega
  refine ⟨?_,?_,done.mem.trans mem,?_⟩
  · rw [done.stack,frame,BitVec.sub_add_cancel]
  · rw [done.pc,mem,frame,savedLink]
  · intro j
    rw [done.saved,mem,frame]
    unfold frameMem
    exact writeWords_word _ _ _ 12 j.val j.isLt (by decide)

#print axioms savedLink
#print axioms Save.restore
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
