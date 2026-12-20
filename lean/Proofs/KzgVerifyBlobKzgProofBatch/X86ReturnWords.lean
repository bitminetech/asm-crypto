import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerValidation
import Proofs.KzgVerifyBlobKzgProofBatch.CallerRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Epilogue
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.X86_64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_word frame_saved_outside savedBase)
open Crypto.X86_64 (savedReg byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Initialize (frame)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (Unchanged)

structure Restores (s u : Cpu) : Prop where
  stack : u.regs.get .rsp = s.regs.get .rsp + 8#64
  pc : u.rip = s.mem.readSize .q (s.regs.get .rsp)
  regs : ∀ j : Fin 6, u.regs.get (savedReg j) = s.regs.get (savedReg j)

structure Reload (s u : Cpu) : Prop where
  stack : u.regs.get .rsp = s.regs.get .rsp + 8#64
  pc : u.rip = u.mem.readSize .q (s.regs.get .rsp)
  regs : ∀ j : Fin 6, u.regs.get (savedReg j) = u.mem.readSize .q ((s.regs.get .rsp - 48#64) + BitVec.ofNat 64 (8 * (5 - j.val)))

variable {l : Caller.Layout} {v : Input} {s u : Cpu}

theorem Reload.restore (r : Reload s u) (space : Caller.Space l v (frame s))
    (held : Unchanged (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory s 6)) (Crypto.X86_64.byteView u.mem) (stackRegion (s.regs.get .rsp) 48))
    (link : (Crypto.X86_64.byteView u.mem).read64 (s.regs.get .rsp) =
      (Crypto.X86_64.byteView (pushedMemory s 6)).read64 (s.regs.get .rsp)) :
    Restores s u := by
  have word := Caller.savedWord held (Initialize.split space.room).savedValid
  refine ⟨r.stack,?_,?_⟩
  · rw [r.pc,byteView_read64,link,← byteView_read64,Entrance.savedLink]
  · intro j
    have same := word (8 * (5 - j.val)) (by omega)
    rw [r.regs,byteView_read64,same]
    rw [← byteView_read64,← frame_saved_memory .entry]
    exact frame_saved_word .entry s j

theorem Reload.unpublished (r : Reload s u) (space : Caller.Space l v (frame s))
    (effect : Caller.Unpublished l v (frame s) 48 (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory s 6)) (Crypto.X86_64.byteView u.mem))
    (slot : Caller.ReturnSlot l v (frame s)) :
    Restores s u :=
  r.restore space effect.saved (effect.returnWord space.room slot)

#print axioms Reload.restore
#print axioms Reload.unpublished
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Epilogue
