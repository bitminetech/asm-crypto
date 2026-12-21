import Proofs.KzgVerifyCellKzgProofBatch.X86RowBindings

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded)
open Entrance.Blocks (Context)
open Entrance.Rows (Bindings Body)
open Entrance (stack)
open PointRow (make)
open X86
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u s : Cpu} {k m : Nat} {proof : Bool}

theorem separate (space : l.Space v (stack u)) :
    (stack u).full.Disjoint (make l v proof k m).input := by
  intro p hit
  cases proof
  · exact space.inputs .commitments p ⟨hit.1,space.valid.commitments.inside p hit.2⟩
  · exact space.inputs .proofs p ⟨hit.1,space.valid.proofs.inside p hit.2⟩

theorem frame (space : l.Space v (stack u)) :
    Frame (make l v proof k m) (stack u).child := by
  have depth : 2568 ≤ (stack u).depth := by change _ ≤ 3688; decide
  refine ⟨depth.trans (Stack.available space.room),?_,?_⟩
  · exact fun p hit => space.scratch p ⟨Stack.child_in space.room depth p hit.1,hit.2⟩
  · change (stack u).returnSlot.Valid
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid space.room)
      (by change 3688 + 8 ≤ 3944; decide)

theorem start (b : Bindings l v u s m) (space : l.Space v (stack u))
    (idx : s.regs.get .rax = BitVec.ofNat 64 k)
    (body : Body c (row (make l v proof k m)) s) : Start (make l v proof k m) c s := by
  obtain ⟨src,dst⟩ := b.addresses proof idx
  refine ⟨body,src,dst,?_⟩
  rw [b.sp]
  exact frame space

theorem encoded (b : Bindings l v u s m) (space : l.Space v (stack u))
    (ok : Ready v) (data : l.Contents v (byteView s.mem))
    (lt : k < v.commitments.size) (le : m ≤ k)
    (h : Start (make l v proof k m) c s) :
    callerEncoded (launch (make l v proof k m) c s) =
      if proof then v.proofs[k]'(lt.trans_eq ok.proofs.symm) else v.commitments[k] := by
  have away : (⟨s.regs.get .rsp - 8#64,8⟩ : Region).Disjoint (make l v proof k m).input := by
    rw [b.sp]
    exact fun p hit => separate space p ⟨Stack.link_in space.room p hit.1,hit.2⟩
  rw [h.bytes (PointRow.make_valid space.valid ok proof lt le) away]
  exact PointRow.input_bytes data ok proof lt m

#print axioms frame
#print axioms start
#print axioms encoded
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
