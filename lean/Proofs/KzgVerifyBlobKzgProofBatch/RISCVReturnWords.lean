import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerValidation
import Proofs.KzgVerifyBlobKzgProofBatch.CallerRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Epilogue
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Crypto.Kzg.BatchImages.RISCV64 (startCode ops reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchImages.RISCV64 (stackMemory)
open Crypto.Poly1305.RISCV64 (savedOffset reservedStack savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_mem frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Initialize (frame)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (Unchanged)

structure Restores (s u : CPU) : Prop where
  stack : u.reg 2 = s.reg 2
  pc : u.pc = s.reg 1 &&& ~~~(1#64)
  regs : ∀ j : Fin 13, u.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register

structure Reload (s u : CPU) : Prop where
  stack : u.reg 2 = s.reg 2
  pc : u.pc = u.mem.read64 (s.reg 2 - 112#64) &&& ~~~(1#64)
  regs : ∀ j : Fin 13, u.reg (frameSlot j.val).register = u.mem.read64 ((s.reg 2 - 112#64) + BitVec.ofNat 64 (8 * j.val))

variable {l : Caller.Layout} {v : Input} {s u : CPU}

theorem Reload.restore (r : Reload s u) (space : Caller.Space l v (frame s))
    (held : Unchanged (Crypto.Kzg.BatchImages.RISCV64.stackMemory s) u.mem (stackRegion (s.reg 2) 112)) :
    Restores s u := by
  have word := Caller.savedWord held (Initialize.split space.room).savedValid
  refine ⟨r.stack,?_,?_⟩
  · have lr := word 0 (by decide)
    change u.mem.read64 (s.reg 2 - 112#64 + 0#64) = (stackMemory s).read64 (s.reg 2 - 112#64 + 0#64) at lr
    rw [BitVec.add_zero] at lr
    rw [r.pc,lr,Entrance.savedLink]
  · intro j
    have same := word (8 * j.val) (by omega)
    rw [r.regs,same]
    unfold stackMemory
    exact writeWords_word _ _ _ 13 j.val j.isLt (by decide)

theorem Reload.unpublished (r : Reload s u) (space : Caller.Space l v (frame s))
    (effect : Caller.Unpublished l v (frame s) 112 (Crypto.Kzg.BatchImages.RISCV64.stackMemory s) u.mem) :
    Restores s u :=
  r.restore space effect.saved

#print axioms Reload.restore
#print axioms Reload.unpublished
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Epilogue
