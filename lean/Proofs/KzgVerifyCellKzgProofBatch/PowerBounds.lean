import Proofs.KzgVerifyCellKzgProofBatch.PowerSeed
import Proofs.KzgVerifyBlobKzgProofBatch.WeightBounds
import Proofs.KzgBatchInverse.Operands

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Powers
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open VerifyBlobKzgProofBatch.Weights (Bounds)
open BatchInverse (residue scalar_same slot_aligned)
open FrInverse (encoded_canonical)
open Table (Room)

variable {l : Layout} {v : Input} {k : Stack} {m t : Arm64.Memory} {x : Fr} {i : Nat}

theorem shifted (l : Layout) (v : Input) (i : Nat) :
    (cell l v 0).base + (BitVec.ofNat 64 i <<< 5) = (cell l v i).base := by
  rw [base]
  unfold cell BatchInverse.slot Crypto.HMACSHA256.regionSlice
  simp only [BitVec.ofNat_mul]
  bv_omega

theorem previous (l : Layout) (v : Input) (i : Nat) :
    (cell l v (i+1)).base - 32#64 = (cell l v i).base := by
  simp only [cell,BatchInverse.slot,Crypto.HMACSHA256.regionSlice,Nat.mul_succ,BitVec.ofNat_add]
  bv_omega

theorem field (l : Layout) (v : Input) :
    l.work + 8#64 + 262144#64 = (Transcript.field l v).base := by
  rw [BitVec.add_assoc];rfl

theorem Progress.keep (h : Progress l v x i m) (r : Room l v k)
    (same : Unchanged m t (l.scratch v)) : Progress l v x i t := by
  have f := (Transcript.usable r).2
  refine ⟨h.bound,(scalar_same f.valid rfl (fun q hit => same q (f.inside q hit))).trans h.scalar,?_⟩
  intro j lt
  obtain ⟨ok,arr,_⟩ := location r (lt.trans_le h.bound)
  refine (scalar_same ok rfl ?_).trans (h.values j lt)
  exact fun q hit => same q ((Columns.usable r.space.valid r.ready 5 (by decide)).inside q (arr q hit))

theorem Progress.bounds (h : Progress l v x (i+1) m) (r : Room l v k)
    (lt : i+1 < v.commitments.size) :
    Bounds (l.scratch v) (cell l v i) (Transcript.field l v) (cell l v (i+1)) m := by
  have f := (Transcript.usable r).2
  have column := Columns.usable r.space.valid r.ready 5 (by decide)
  obtain ⟨a,aa,_⟩ := location r (by omega : i < v.commitments.size)
  obtain ⟨b,bb,away⟩ := location r lt
  refine ⟨a,f.valid,b,slot_aligned _ column.aligned i,f.aligned,slot_aligned _ column.aligned (i+1),
    fun q hit => separate r (Nat.lt_succ_self i) lt q hit.symm,fun q hit => away q hit.symm,?_,?_⟩
  · rintro q (prev | challenge | dest)
    · exact column.inside q (aa q prev)
    · exact f.inside q challenge
    · exact column.inside q (bb q dest)
  · rw [h.scalar]
    exact encoded_canonical _

#print axioms shifted
#print axioms previous
#print axioms field
#print axioms Progress.keep
#print axioms Progress.bounds
end Crypto.Kzg.VerifyCellKzgProofBatch.Powers
