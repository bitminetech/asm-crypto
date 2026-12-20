import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceCode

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


open Crypto.Kzg.BatchImages.ARM64 (startCode guardOps reportShort)
open Records (Context Events)


def cpu (k : Part) (s : State) := runDecoded (block k) s
def log (k : Part) (s : State) : Events := decodedEvents (block k) s

structure Step (ctx : Context) (k : Part) (s : State) : Prop where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (offset k)
  profile : ctx.profile ∈ arm64ShaCalls
  image : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem

variable {ctx : Context} {k : Part} {s t : State}

theorem Step.run (h : Step ctx k s) (live : (cpu k s).status = .Running) :
    LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (log k s) (cpu k s) :=
  PointArgs.sequence (p := ctx.profile) (start := offset k) (instructions := block k)
    (placed k h.profile) h.pc h.image live

def count : Part → Nat
  | .save => 12
  | .capacity => 5
  | .keys => 3
  | .proofs => 3
  | .short => 9
  | .bad => 9

theorem length (k : Part) (s : State) : (log k s).length = count k := by
  cases k <;> rfl

#print axioms Step.run
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
