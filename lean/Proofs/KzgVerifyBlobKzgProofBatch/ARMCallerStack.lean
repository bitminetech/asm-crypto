import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializePositions
import Proofs.KzgVerifyBlobKzgProofBatch.CallerFrame
import Proofs.BlsPairingCheck.ARMPorts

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


attribute [local irreducible] loadedArgs scaled stored cpu

variable {ctx : Context} {s t : State}

open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Baseline (Address Region)
open Entrance (captured snapshot Snapshot)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)

def frame (s : State) : Stack := ⟨s.sp,176,0,3856⟩

theorem documented (s : State) : (frame s).size = 4032 := rfl

theorem split (ok : (frame s).fits) : Caller.Split (frame s) 80 96 :=
  Caller.splitFrame ok rfl

theorem capturedStack (s : State) : (captured s).stack = (frame s).body := by
  rfl

theorem saved :
    StackSlots.Preserved (s.sp - 96#64) 96 s.mem (frameMem s 96) := by
  intro q away
  exact writeWords_outside _ _ _ 12 q away

theorem saveInputs {l : Caller.Layout} {v : Input}
    (space : Caller.Space l v (frame s)) (data : Caller.Contents l v s.mem) :
    Caller.Contents l v (frameMem s 96) :=
  space.transport data (split space.room).savedIn
    ((saved (s := s)).outside (split space.room).savedValid)

theorem pairStack (fit : (frame s).fits)
    (enter : t.sp = (frame s).child) :
    (Crypto.BlsPairingCheck.ARM64.stack t).fits ∧
    Within (Crypto.BlsPairingCheck.ARM64.stack t).full (frame s).full ∧
    (Crypto.BlsPairingCheck.ARM64.stack t).full.Disjoint (stackRegion (s.sp) 96) := by
  have fits := fit
  let k := frame s
  have room : 3856 ≤ k.depth := Nat.le_refl _
  change 3856 ≤ (t.sp).toNat ∧ Within (stackRegion (t.sp) 3856) k.full ∧
    (stackRegion (t.sp) 3856).Disjoint (stackRegion (s.sp) 96)
  rw [enter]
  refine ⟨Nat.le_trans room (Stack.available fits),Stack.child_in fits room,?_⟩
  have sub := (split fit).savedLocal
  exact fun q h => Stack.child_local fits room q ⟨h.1,sub q h.2⟩

#print axioms documented
#print axioms split
#print axioms capturedStack
#print axioms saved
#print axioms saveInputs
#print axioms pairStack
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
