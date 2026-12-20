import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)

def cpu (s : State) := runDecoded ops s
def log (s : State) : Events := decodedEvents ops s

structure Step (ctx : Context) (s : State) : Prop where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (start)
  profile : ctx.profile ∈ arm64ShaCalls
  image : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem

variable {ctx : Context} {s t : State}

theorem Step.run (h : Step ctx s) (live : (cpu s).status = .Running) :
    LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (log s) (cpu s) :=
  PointArgs.sequence (p := ctx.profile) (start := start) (instructions := ops)
    (linked h.profile) h.pc h.image live

theorem length (s : State) : (log s).length = 31 := by
  rw [log,Crypto.HMACSHA256.ARM64.decodedEvents_length]
  rfl

#print axioms Step.run
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
