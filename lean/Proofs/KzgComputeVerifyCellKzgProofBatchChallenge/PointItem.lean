import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Temporary

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open Crypto.Baseline (Address Region)
open EthLib.Cryptography.Kzg (Bytes48)

/-- Both point-validation loops call the same linked routine. They read
different arrays and map a nonzero result to distinct public errors. -/
inductive PointItem (q : Request)
  | commitment (i : Fin q.m)
  | proof (i : Fin q.proofs.size)

namespace PointItem
variable {b : Buffers} {q : Request} {m : Arm64.Memory}

def input (b : Buffers) : PointItem q → Region
  | .commitment i => b.commitments.item 48 i.val
  | .proof i => b.proofs.item 48 i.val

def bytes : PointItem q → Bytes48
  | .commitment i => q.commitments[i.val]
  | .proof i => q.proofs[i.val]

def ok : PointItem q → Prop
  | .commitment i => q.commitOK i
  | .proof i => q.proofOK i

theorem status (x : PointItem q) :
    Crypto.KzgValidateG1.status x.bytes = 0 ↔ x.ok := by cases x <;> rfl

theorem read (x : PointItem q) (h : b.Payload q m) (j : Fin 48) :
    m.read8 ((x.input b).base + BitVec.ofNat 64 j.val) = x.bytes[j.val].toBitVec := by
  cases x with
  | commitment i => exact h.commitment i j
  | proof i => exact h.proof i j

theorem valid (x : PointItem q) (v : b.Valid q) : (x.input b).Valid := by
  cases x with
  | commitment i => exact v.commitments.validItem i.isLt
  | proof i => exact v.proofs.validItem i.isLt

theorem align (x : PointItem q) (v : b.Valid q) : (x.input b).base.toNat % 8 = 0 := by
  cases x with
  | commitment i => exact v.commitments.alignedItem (by decide) i.isLt
  | proof i => exact v.proofs.alignedItem (by decide) i.isLt

theorem shared (x : PointItem q) (v : b.Valid q) (p : Address) (hit : (x.input b).Contains p) :
    ∃ r ∈ b.shared, r.Contains p := by
  cases x with
  | commitment i =>
    exact ⟨b.commitments.region,by simp [Buffers.shared],v.commitments.item_inside i.isLt p hit⟩
  | proof i => exact ⟨b.proofs.region,by simp [Buffers.shared],v.proofs.item_inside i.isLt p hit⟩

#print axioms read
#print axioms shared
end PointItem
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
