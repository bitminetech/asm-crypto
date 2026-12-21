import Proofs.KzgVerifyCellKzgProofBatch.ScaleLocations
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Linear
open EthLib.Cryptography.Kzg (KzgError KZGProof CosetEvals computePowers)
open Crypto.Kzg.G1Fft (HasPoint pointSlot same_point)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Table (Prefix Room)
open Powers (Progress challenge)

variable {l : Layout} {v : Input} {k : Stack} {m t : Arm64.Memory} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {a : Values}

theorem scaleData (l : Layout) (v : Input) (kept : Nat) :
    (scaled.request l v kept).data = Columns.area l v 3 := proofData l v kept

theorem scaleTable (l : Layout) (v : Input) (kept : Nat) :
    (scaled.request l v kept).table = Columns.area l v 8 := by
  change BatchImages.Workspace.slot (l.scratch v) (278528 + 2448*v.commitments.size)
    (32*v.commitments.size) = _
  simp only [Columns.area,Columns.bytes,Columns.offset]
  congr 1
  omega

theorem scaledInputs (r : Room l v k) (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (checked : ProofRows.Checked l v p ys ps m) (held : Unchanged m t (Columns.area l v 3))
    (result : ∀ i (hi : i < a.scaled.size),
      BatchInverse.residue t (Scaling.cell l v i).base = FrInverse.encodeValue a.scaled[i]) :
    Data scaled l v a t := by
  obtain ⟨_,len,_⟩ := lengths ok scaled
  constructor
  · intro i hi
    have lt : i < v.commitments.size := hi.trans_eq len
    have bound : i < ps.length := by
      have eq := BatchImages.ArrayLengths.parsed_size _ _ ok.pg
      rw [List.size_toArray] at eq
      exact hi.trans_eq eq
    obtain ⟨x,dec,point⟩ := checked.held i bound
    have eq := mapped ok.pg bound hi
    rw [dec] at eq
    have hx := Except.ok.inj eq
    rw [scaleData,proofSlot,← show x = (a.terms v scaled).1[i] from hx]
    refine point.move (same_point (ProofRows.valid r lt).buffer.valid rfl ?_)
    intro q hit
    apply held q
    rw [← proofSlot] at hit
    exact regionSlice_inside _ _ _ (Columns.usable r.space.valid r.ready 3 (by decide)).valid
      (by change 144 * i + 144 ≤ 144*v.commitments.size; omega) q hit
  · intro i hi
    rw [scaleTable]
    exact result i hi

#print axioms scaleData
#print axioms scaleTable
#print axioms scaledInputs
end Crypto.Kzg.VerifyCellKzgProofBatch.Linear
