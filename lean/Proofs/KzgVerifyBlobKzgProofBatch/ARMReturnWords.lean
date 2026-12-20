import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerValidation
import Proofs.KzgVerifyBlobKzgProofBatch.CallerRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Epilogue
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
open Initialize (frame)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (Unchanged)

structure Restores (s u : State) : Prop where
  stack : u.sp = s.sp
  pc : u.pc = s.readReg64 .lr
  regs : ∀ j : Fin 12, u.readReg64 (savedRegister j.val) = s.readReg64 (savedRegister j.val)

structure Reload (s u : State) : Prop where
  stack : u.sp = s.sp
  pc : u.pc = u.mem.read64 ((s.sp - 96#64) + 8#64)
  regs : ∀ j : Fin 12, u.readReg64 (savedRegister j.val) = u.mem.read64 ((s.sp - 96#64) + BitVec.ofNat 64 (8 * j.val))

variable {l : Caller.Layout} {v : Input} {s u : State}

theorem Reload.restore (r : Reload s u) (space : Caller.Space l v (frame s))
    (held : Unchanged (Crypto.HMACSHA256.ARM64.frameMem s 96) u.mem (stackRegion (s.sp) 96)) :
    Restores s u := by
  have word := Caller.savedWord held (Initialize.split space.room).savedValid
  refine ⟨r.stack,?_,?_⟩
  · rw [r.pc,word 8 (by decide),Entrance.savedLink]
  · intro j
    have same := word (8 * j.val) (by omega)
    rw [r.regs,same]
    unfold frameMem
    exact writeWords_word _ _ _ 12 j.val j.isLt (by decide)

theorem Reload.unpublished (r : Reload s u) (space : Caller.Space l v (frame s))
    (effect : Caller.Unpublished l v (frame s) 96 (Crypto.HMACSHA256.ARM64.frameMem s 96) u.mem) :
    Restores s u :=
  r.restore space effect.saved

#print axioms Reload.restore
#print axioms Reload.unpublished
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Epilogue
