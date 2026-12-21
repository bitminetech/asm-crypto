import Proofs.KzgVerifyCellKzgProofBatch.TotalOperands

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Totals
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within)
open BatchInverse (residue)
open Table (Prefix Room)

structure Bounds (m : Arm64.Memory) (x y z : Address) : Prop where
  validLeft : (⟨x,32⟩ : Region).Valid
  validRight : (⟨y,32⟩ : Region).Valid
  validResult : (⟨z,32⟩ : Region).Valid
  freeLeft : (⟨z,32⟩ : Region).Disjoint ⟨x,32⟩
  freeRight : (⟨z,32⟩ : Region).Disjoint ⟨y,32⟩
  left : residue m x < FrSub.modulus
  right : residue m y < FrSub.modulus

theorem Operands.bounds {l : Layout} {v : Input} {p : Prefix} {a : Values} {i d : Nat}
    {f : Stack} {out : Region} {m : Arm64.Memory} (h : Operands l v p a i d m)
    (r : Room l v f) (valid : out.Valid) (size : out.bytes = 32)
    (sep : out.Disjoint (l.scratch v)) :
    Bounds m (cell l v d).base (Powers.cell l v i).base out.base := by
  have eq : (⟨out.base,32⟩ : Region) = out := by rw [← size]
  have wt := Columns.usable r.space.valid r.ready 6 (by decide)
  have rp := Columns.usable r.space.valid r.ready 5 (by decide)
  have dest := location r (h.bound.trans_le h.batch.short)
  have power := Powers.location r h.lt
  refine ⟨dest.1,power.1,?_,?_,?_,h.canonical.1,h.canonical.2⟩
  · rwa [eq]
  · rw [eq]
    exact fun q hit => sep q ⟨hit.1,wt.inside q (dest.2 q hit.2)⟩
  · rw [eq]
    exact fun q hit => sep q ⟨hit.1,rp.inside q (power.2.1 q hit.2)⟩

#print axioms Operands.bounds
end Crypto.Kzg.VerifyCellKzgProofBatch.Totals
