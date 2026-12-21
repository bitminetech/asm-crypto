import Proofs.KzgVerifyCellKzgProofBatch.X86PowerLaunch

import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightGrant

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion stackRegion scratchRegion linkRegion)
open VerifyBlobKzgProofBatch.Weights (Bounds)
open VerifyBlobKzgProofBatch.X86_64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : Cpu} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : Cpu}

def target (c : Context) := CellRoutine.target call c.base

attribute [local irreducible] args tested launch

theorem Visit.frame (h : Visit c l v (stack u) p x i s) :
    (stackRegion (launch c s)).Valid ∧ (stackRegion (launch c s)).Disjoint (l.scratch v) ∧
    (scratchRegion (launch c s)).Valid ∧ (scratchRegion (launch c s)).Disjoint (l.scratch v) ∧
    (linkRegion (launch c s)).Valid ∧ (linkRegion (launch c s)).Disjoint (l.scratch v) := by
  have space := h.cursor.bank.room.space
  have eq : (launch c s).regs.get .rsp = (stack u).child := by
    exact h.fields.2.2.2.1
  have depth : 40 ≤ (stack u).depth := by change _ ≤ 3688;decide
  unfold stackRegion scratchRegion linkRegion Crypto.Kzg.FrMul.X86_64.savedBase
  rw [eq]
  have len : 48 ≤ 40 + (stack u).link := by change 48 ≤ 40 + 8;decide
  have small : 40 ≤ 40 + (stack u).link := Nat.le_trans (by decide : 40 ≤ 48) len
  have link : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid space.room)
      (by change 3688 + 8 ≤ 3944; decide)
  refine ⟨VerifyBlobKzgProofBatch.Caller.wideValid space.room depth len,?_,VerifyBlobKzgProofBatch.Caller.wideValid space.room depth small,?_,link,?_⟩
  · intro q hit
    rcases VerifyBlobKzgProofBatch.Caller.window space.room depth len hit.1 with a | b
    · exact space.scratch q ⟨Stack.child_in space.room depth q a,hit.2⟩
    · exact space.scratch q ⟨Stack.link_in space.room q b,hit.2⟩
  · exact fun q hit => space.scratch q ⟨Stack.child_in space.room depth q hit.1,hit.2⟩
  · exact fun q hit => space.scratch q ⟨Stack.link_in space.room q hit.1,hit.2⟩

theorem Visit.progress (h : Visit c l v (stack u) p x i s) :
    Progress l v x (i+1) (byteView (launch c s).mem) := by
  apply h.cursor.data.keep h.cursor.bank.room
  intro q hit
  have link := h.frame.2.2.2.2
  have pos : (launch c s).regs.get .rsp = (args (tested s)).regs.get .rsp - 8#64 := by
    unfold launch
    simp [Calls.entered]
  have mem : (launch c s).mem =
      (args (tested s)).mem.writeSize .q ((launch c s).regs.get .rsp) (CellRoutine.link 5 call c.base) := by
    rw [pos]
    unfold launch
    rfl
  rw [mem,h.ready.2.1,Crypto.X86_64.byteView_write64]
  exact Crypto.BlsPairingCheck.outside_store _ _ link.1 q (fun bad => link.2 q ⟨bad,hit⟩)

theorem Visit.regions (h : Visit c l v k p x i s) :
    leftRegion (launch c s) = cell l v i ∧
    rightRegion (launch c s) = Transcript.field l v ∧
    resultRegion (launch c s) = cell l v (i+1) := by
  obtain ⟨a,b,d,_⟩ := h.fields
  exact ⟨congrArg (fun q => (⟨q,32⟩ : Region)) a,congrArg (fun q => (⟨q,32⟩ : Region)) b,
    congrArg (fun q => (⟨q,32⟩ : Region)) d⟩

theorem Visit.bounds (h : Visit c l v (stack u) p x i s) :
    Bounds (l.scratch v) (leftRegion (launch c s)) (rightRegion (launch c s))
      (resultRegion (launch c s)) (byteView (launch c s).mem) := by
  rw [h.regions.1,h.regions.2.1,h.regions.2.2]
  exact h.progress.bounds h.cursor.bank.room h.lt

def Visit.invoke (h : Visit c l v (stack u) p x i s)
    (access : MulAccess (l.scratch v) (Powers.target c) c.auth (launch c s)) : Invocation (Powers.target c) :=
  access.invoke h.bounds (by unfold launch Powers.target; rfl)
    (by
      have ok (z : Cpu) : (Calls.entered call c.base z).ms = z.ms := rfl
      unfold launch
      rw [ok]
      exact h.ready.1.2.2.2.2.2.2.2.trans h.cursor.live) h.frame

#print axioms Visit.frame
#print axioms Visit.progress
#print axioms Visit.regions
#print axioms Visit.bounds
#print axioms Visit.invoke
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
