import Proofs.KzgVerifyCellKzgProofBatch.TotalBounds

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Totals
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256.ARM64 (writeWords)
open BatchInverse (residue)
open Table (Prefix Room)

def copied (m : Arm64.Memory) (src dst : Address) :=
  writeWords m dst (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) 4

theorem copy_result (m : Arm64.Memory) (src dst : Region) (valid : dst.Valid) (width : dst.bytes = 32) :
    BatchInverse.Stored dst m (copied m src.base dst.base) (residue m src.base) := by
  have h := BatchInverse.write_block m dst valid width
    (fun i => m.read64 (src.base + BitVec.ofNat 64 (8 * i)))
  refine ⟨h.frame,h.result.trans ?_⟩
  simp only [residue,Crypto.P256.ModAdd.ARM64.readLimbs,Nat.mul_zero,BitVec.add_zero]

theorem Operands.dest {l : Layout} {v : Input} {p : Prefix} {a : Values} {i d : Nat}
    {f : Stack} {out : Region} {m : Arm64.Memory} (h : Operands l v p a i d m)
    (r : Room l v f) (sep : out.Disjoint (l.scratch v)) :
    (cell l v d).Valid ∧ Within (cell l v d) (l.scratch v) ∧ out.Disjoint (cell l v d) := by
  have wt := Columns.usable r.space.valid r.ready 6 (by decide)
  have info := location r (h.bound.trans_le h.batch.short)
  have inside : Within (cell l v d) (l.scratch v) := fun q hit => wt.inside q (info.2 q hit)
  exact ⟨info.1,inside,fun q hit => sep q ⟨hit.1,inside q hit.2⟩⟩

#print axioms copy_result
#print axioms Operands.dest
end Crypto.Kzg.VerifyCellKzgProofBatch.Totals
