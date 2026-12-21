import Proofs.KzgVerifyCellKzgProofBatch.TableImpact
import Proofs.KzgVerifyCellKzgProofBatch.PointResult

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Table
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.G1Fft (HasPoint same_point)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point uncompressG1)
open VerifyBlobKzgProofBatch (Point)
open PointRow (make)

def destination (l : Layout) (v : Input) (j : Nat) := (make l v false j j).output

def Points (l : Layout) (v : Input) (p : Prefix) (m : Arm64.Memory) : Prop :=
  ∀ (j : Nat) (lt : j < p.keys.size),
    ∃ x : Point, uncompressG1 p.keys[j].bytes = .ok x ∧ HasPoint m (destination l v j) x

variable {l : Layout} {v : Input} {k : Stack} {m n : Arm64.Memory} {p : Prefix}
  {i j d : Nat} {key : KZGCommitment} {x : Point}

theorem Points.empty (l : Layout) (v : Input) (m : Arm64.Memory) : Points l v .empty m := by
  intro j h
  exact absurd h (Nat.not_lt_zero _)

theorem Room.preserve (r : Room l v k) (lt : p.size < v.commitments.size)
    (le : j ≤ p.keys.size) (key : KZGCommitment) (point : HasPoint m (destination l v j) x) :
    HasPoint (update l v k p key m) (destination l v j) x := by
  have inside := lt_of_le_of_lt (le.trans p.sizes.1) lt
  have valid := PointRow.make_valid r.space.valid r.ready false inside (Nat.le_refl j)
  have away (col : Nat) (c : col < 2) :
      (Columns.area l v col).Disjoint (destination l v j) := by
    apply valid.ready.separate
    · change Columns.offset v.commitments.size col + Columns.bytes v.commitments.size col ≤
        278528 + 16*v.commitments.size + 0 + 144*j
      match col with
      | 0 | 1 => simp only [Columns.offset,Columns.bytes]; omega
    · have sp := valid.ready.space
      have lt' := valid.range
      have le' := valid.kept
      unfold PointRow.offset
      split <;> omega
  apply point.move
  apply same_point valid.buffer.valid rfl
  intro q hit
  exact r.stable lt key m q (fun z => r.space.scratch q ⟨z,valid.buffer.inside q hit⟩)
    (fun z => away 0 (by decide) q ⟨z,hit⟩) (fun z => away 1 (by decide) q ⟨z,hit⟩)

theorem Points.validate (h : Points l v p m) (r : Room l v k)
    (lt : p.size < v.commitments.size)
    (change : Impact k d (make l v false p.size p.keys.size) m n) : Points l v p n := by
  have valid := PointRow.make_valid r.space.valid r.ready false lt p.sizes.1
  intro j hj
  obtain ⟨z,decoded,point⟩ := h j hj
  have old := PointRow.make_valid r.space.valid r.ready false
    (lt_of_lt_of_le hj (p.sizes.1.trans lt.le)) (Nat.le_refl j)
  refine ⟨z,decoded,point.move (same_point old.buffer.valid rfl ?_)⟩
  intro q hit
  exact change.outside r.space.room q (fun z => r.space.scratch q ⟨z,old.buffer.inside q hit⟩)
    (fun z => valid.earlier (j := j) hj q ⟨hit,z⟩)

theorem Points.push (h : Points l v p m) (r : Room l v k)
    (lt : p.size < v.commitments.size)
    (good : validateKzgG1Point key.bytes = .ok x)
    (point : HasPoint m (destination l v p.keys.size) x) :
    Points l v (p.push key) (update l v k p key m) := by
  unfold Points
  rw [(p.growth key).1]
  split
  · intro j hj
    rw [Array.getElem_push]
    split
    · next prev =>
      obtain ⟨y,eq,held⟩ := h j prev
      exact ⟨y,eq,r.preserve lt prev.le key held⟩
    · next last =>
      rw [Array.size_push] at hj
      have eq : j = p.keys.size := by omega
      subst j
      exact ⟨x,(VerifyKzgProof.validation _).2 _ good,r.preserve lt (Nat.le_refl _) key point⟩
  · intro j hj
    obtain ⟨y,eq,held⟩ := h j hj
    exact ⟨y,eq,r.preserve lt hj.le key held⟩

theorem Points.stack (h : Points l v p m) (r : Room l v k) (bound : p.size ≤ v.commitments.size)
    (same : Layout.StackOnly k m n) : Points l v p n := by
  intro j hj
  obtain ⟨y,eq,point⟩ := h j hj
  have valid := PointRow.make_valid r.space.valid r.ready false
    (lt_of_lt_of_le hj (p.sizes.1.trans bound)) (Nat.le_refl j)
  exact ⟨y,eq,point.move (same_point valid.buffer.valid rfl
    (fun q hit => same q (fun z => r.space.scratch q ⟨z,valid.buffer.inside q hit⟩)))⟩

#print axioms Points.stack
#print axioms Points.empty
#print axioms Room.preserve
#print axioms Points.validate
#print axioms Points.push
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
