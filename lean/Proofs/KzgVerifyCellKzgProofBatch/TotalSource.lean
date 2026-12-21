import Proofs.KzgVerifyCellKzgProofBatch.TotalAdvance
import Proofs.KzgVerifyCellKzgProofBatch.LinearProofs

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Totals
open Crypto.BlsMillerLoop (Stack Unchanged)
open BatchInverse (residue scalar_same)
open Table (Prefix Room)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals computePowers)
open Powers (challenge Progress)
open Crypto.Kzg.G1Fft (HasPoint same_point)

structure Source (l : Layout) (v : Input) (p : Prefix) (a : Values) (m : Arm64.Memory) : Prop where
  table : Table.Stored l v p m
  powers : ∀ i (hi : i < a.powers.size),
    residue m (Powers.cell l v i).base = FrInverse.encodeValue a.powers[i]
  result : HasPoint m (Linear.output .proofs l v) (a.term v .proofs)

variable {m t n : Arm64.Memory} {l : Layout} {v : Input} {p : Prefix} {a : Values}
  {f : Stack} {ys : List CosetEvals} {ps : List KZGProof}

theorem source (r : Room l v f) (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (table : Table.Stored l v p t)
    (progress : Progress l v (challenge v p ys ps) v.commitments.size m)
    (same : Unchanged m t (Columns.area l v 5))
    (result : HasPoint n (Linear.output .proofs l v) (a.term v .proofs))
    (out : Unchanged n t (Linear.output .proofs l v)) : Source l v p a t := by
  have info := Linear.output_info .proofs r
  refine ⟨table,?_,result.move (same_point info.valid rfl out)⟩
  intro i hi
  have lt := hi.trans_eq (batch ok).powers
  have pos := Powers.location r lt
  refine (scalar_same pos.1 rfl (fun q hit => same q (pos.2.1 q hit))).trans ?_
  have pow : a.powers = computePowers (challenge v p ys ps) v.commitments.size := by
    simpa only [challenge,Table.Prefix.keys,Table.Prefix.places,List.toList_toArray,
      List.size_toArray,List.length_map,ok.indices] using ok.powersOK
  generalize a.powers = arr at hi pow ⊢
  subst arr
  exact progress.values i lt

theorem outside (r : Room l v f)
    (same : ∀ q, ¬f.full.Contains q → ¬(area l v).Contains q → t.cells q = m.cells q) :
    Unchanged m t (Linear.output .proofs l v) := by
  intro q hit
  have inside := (Linear.output_info .proofs r).inside q hit
  exact same q (fun bad => r.space.scratch q ⟨bad,inside⟩)
    (fun bad => (Linear.prior .proofs r (i := 6) (by decide)).2 q ⟨bad,hit⟩)

theorem Source.keep (h : Source l v p a m) (r : Room l v f) (b : Batch p a v)
    (same : ∀ q, ¬f.full.Contains q → ¬(area l v).Contains q → t.cells q = m.cells q) :
    Source l v p a t := by
  have prior : ∀ i < 6, Unchanged m t (Columns.area l v i) := by
    intro i hi q hit
    have col := Columns.usable r.space.valid r.ready i (by omega)
    exact same q (fun bad => r.space.scratch q ⟨bad,col.inside q hit⟩)
      (fun bad => Columns.separate r.space.valid r.ready hi (by decide) q ⟨hit,bad⟩)
  refine ⟨h.table.keep r (prior 0 (by decide)) (prior 1 (by decide)),?_,
    h.result.move (same_point (Linear.output_info .proofs r).valid rfl (outside r same))⟩
  intro i hi
  have pos := Powers.location r (hi.trans_eq b.powers)
  exact (scalar_same pos.1 rfl (fun q hit => prior 5 (by decide) q (pos.2.1 q hit))).trans
    (h.powers i hi)

#print axioms source
#print axioms outside
#print axioms Source.keep
end Crypto.Kzg.VerifyCellKzgProofBatch.Totals
