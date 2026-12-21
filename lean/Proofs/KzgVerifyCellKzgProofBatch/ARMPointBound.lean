import Proofs.KzgVerifyCellKzgProofBatch.ARMRowBindings

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes)
open Entrance.Blocks (Context)
open Entrance.Rows (Bindings Body)
open Entrance (stack)
open PointRow (make)
open Arm64 (State)

variable {c : Context} {l : Layout} {v : Input} {u s : State} {k m : Nat} {proof : Bool}

theorem separate (space : l.Space v (stack u)) :
    (stack u).full.Disjoint (make l v proof k m).input := by
  intro p hit
  cases proof
  · exact space.inputs .commitments p ⟨hit.1,space.valid.commitments.inside p hit.2⟩
  · exact space.inputs .proofs p ⟨hit.1,space.valid.proofs.inside p hit.2⟩

theorem frame (space : l.Space v (stack u)) :
    Frame (make l v proof k m) (stack u).child := by
  have depth : 2736 ≤ (stack u).depth := by change _ ≤ 3856; decide
  refine ⟨depth.trans (Stack.available space.room),?_,?_⟩
  · exact fun p hit => space.scratch p ⟨Stack.child_in space.room depth p hit.1,hit.2⟩
  · have small : 2640 ≤ (stack u).depth := by change _ ≤ 3856; decide
    exact fun p hit => separate space p ⟨Stack.child_in space.room small p hit.1,hit.2⟩

theorem start (b : Bindings l v u s m) (space : l.Space v (stack u))
    (idx : s.readReg64 .x27 = BitVec.ofNat 64 k)
    (body : Body c (row (make l v proof k m)) s) : Start (make l v proof k m) c s := by
  obtain ⟨src,dst⟩ := b.addresses proof idx
  refine ⟨body,src,dst,?_⟩
  rw [b.sp]
  simpa [Stack.child,Entrance.stack] using (frame (proof := proof) (k := k) (m := m) space)

theorem encoded
    (ok : Ready v) (data : l.Contents v s.mem)
    (lt : k < v.commitments.size)
    (h : Start (make l v proof k m) c s) :
    inputBytes (launch (make l v proof k m) c s) =
      if proof then v.proofs[k]'(lt.trans_eq ok.proofs.symm) else v.commitments[k] := by
  rw [h.bytes]
  exact PointRow.input_bytes data ok proof lt m

#print axioms frame
#print axioms start
#print axioms encoded
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
