import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializePositions
import Proofs.KzgVerifyBlobKzgProofBatch.CallerFrame
import Proofs.BlsPairingCheck.RISCVPorts

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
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

open Records (Context Events)


attribute [local irreducible] loadedArgs scaled stored cpu

variable {ctx : Context} {s t : CPU}

open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Baseline (Address Region)
open Entrance (captured snapshot Snapshot)
open Crypto.Kzg.BatchImages.RISCV64 (stackMemory)
open Crypto.Poly1305.RISCV64 (reservedStack)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

def frame (s : CPU) : Stack := ⟨s.reg 2,160,0,3904⟩

theorem documented (s : CPU) : (frame s).size = 4064 := rfl

theorem split (ok : (frame s).fits) : Caller.Split (frame s) 48 112 :=
  Caller.splitFrame ok rfl

theorem capturedStack (s : CPU) : (captured s).stack = (frame s).body := by
  rfl

theorem saved :
    StackSlots.Preserved (s.reg 2 - 112#64) 112 s.mem (stackMemory s) := by
  intro q away
  exact writeWords_outside _ _ _ 13 q (Nat.le_trans (by decide : 8 * 13 ≤ 112) away)

theorem saveInputs {l : Caller.Layout} {v : Input}
    (space : Caller.Space l v (frame s)) (data : Caller.Contents l v s.mem) :
    Caller.Contents l v (stackMemory s) :=
  space.transport data (split space.room).savedIn
    ((saved (s := s)).outside (split space.room).savedValid)

def released (s : CPU) : Stack := ⟨s.reg 2,112,0,3952⟩

theorem release (s : CPU) : (frame s).child + 48#64 = (released s).child := by
  change s.reg 2 - 160#64 - 0#64 + 48#64 = s.reg 2 - 112#64 - 0#64
  bv_omega

theorem pairStack (fit : (frame s).fits)
    (enter : t.reg 2 = (frame s).child + 48#64) :
    (Crypto.BlsPairingCheck.RISCV64.stack t).fits ∧
    Within (Crypto.BlsPairingCheck.RISCV64.stack t).full (frame s).full ∧
    (Crypto.BlsPairingCheck.RISCV64.stack t).full.Disjoint (stackRegion (s.reg 2) 112) := by
  rw [release] at enter
  have fits : (released s).fits := fit
  let k := released s
  have room : 3952 ≤ k.depth := Nat.le_refl _
  change 3952 ≤ (t.reg 2).toNat ∧ Within (stackRegion (t.reg 2) 3952) k.full ∧
    (stackRegion (t.reg 2) 3952).Disjoint (stackRegion (s.reg 2) 112)
  rw [enter]
  refine ⟨Nat.le_trans room (Stack.available fits),Stack.child_in fits room,?_⟩
  exact Stack.child_local fits room

#print axioms documented
#print axioms split
#print axioms capturedStack
#print axioms saved
#print axioms saveInputs
#print axioms release
#print axioms pairStack
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
