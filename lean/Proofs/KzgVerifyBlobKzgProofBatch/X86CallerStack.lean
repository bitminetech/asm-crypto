import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializePositions
import Proofs.KzgVerifyBlobKzgProofBatch.CallerFrame
import Proofs.BlsPairingCheck.X86Ports

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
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


open Records (Context Events)


attribute [local irreducible] loadedArgs scaled stored cpu

variable {ctx : Context} {s t : Cpu}

open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Baseline (Address Region)
open Entrance (captured snapshot Snapshot)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_outside frame_saved_memory)
open Crypto.X86_64 (byteView)
open Crypto.Poly1305.X86_64 (callerStack)

def frame (s : Cpu) : Stack := ⟨s.regs.get .rsp,152,8,3688⟩

theorem documented (s : Cpu) : (frame s).size + 8 = 3856 := rfl

theorem split (ok : (frame s).fits) : Caller.Split (frame s) 104 48 :=
  Caller.splitFrame ok rfl

theorem capturedStack (s : Cpu) : (captured s).stack = (frame s).body := by
  change s.regs.get .rsp - 48#64 - 104#64 = s.regs.get .rsp - 152#64
  bv_omega

theorem saved :
    StackSlots.Preserved (s.regs.get .rsp - 48#64) 48 (byteView s.mem) (byteView (pushedMemory s 6)) := by
  intro q away
  have eq := frame_saved_outside .entry s q away
  rw [frame_saved_memory] at eq
  exact Crypto.BlsKeyValidatePoint.X86_64.byteView_cells eq

theorem saveInputs {l : Caller.Layout} {v : Input}
    (space : Caller.Space l v (frame s)) (data : Caller.Contents l v (byteView s.mem)) :
    Caller.Contents l v (byteView (pushedMemory s 6)) :=
  space.transport data (split space.room).savedIn
    ((saved (s := s)).outside (split space.room).savedValid)

theorem pairStack (fit : (frame s).fits)
    (enter : t.regs.get .rsp = (frame s).child) :
    (Crypto.BlsPairingCheck.X86_64.stack t).fits ∧
    Within (Crypto.BlsPairingCheck.X86_64.stack t).full (frame s).full ∧
    (Crypto.BlsPairingCheck.X86_64.stack t).full.Disjoint (stackRegion (s.regs.get .rsp) 48) := by
  have fits := fit
  let k := frame s
  have room : 3688 ≤ k.depth := Nat.le_refl _
  change 3688 ≤ (t.regs.get .rsp).toNat ∧ Within (stackRegion (t.regs.get .rsp) 3688) k.full ∧
    (stackRegion (t.regs.get .rsp) 3688).Disjoint (stackRegion (s.regs.get .rsp) 48)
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
