import Proofs.KzgBatchInverse.Traversal
import Proofs.KzgBatchInverse.Copy

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline (Address Region)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

/-- A field call can use its own scratch stack and write exactly one field result. -/
structure FieldCall (f : Stack) (dst : Region) (m n : Arm64.Memory) (v : Fr) : Prop where
  result : residue n dst.base = encodeValue v
  unchanged : ∀ p, ¬f.callee.Contains p → ¬dst.Contains p → n.cells p = m.cells p

variable {r : Request} {f : Stack} {a b : Region} {i : Nat} {pre x inv v : Fr}
  {m n k u w y : Arm64.Memory}

theorem Stack.Good.isolated (g : f.Good) :
    (∀ p, f.callee.Contains p → f.area.Contains p) ∧ f.callee.Disjoint f.product ∧
    f.callee.Disjoint f.inverse ∧ f.callee.Disjoint f.savedArea := by
  have h : f.product = f.part (f.child+0) 32 := by simpa [Stack.product] using (f.base 0 32).symm
  have j : f.inverse = f.part (f.child+32) 32 := (f.base 32 32).symm
  rw [h,j]
  have := g.fits
  unfold Stack.callee Stack.savedArea
  refine ⟨g.inside _ _ ?_,g.separate _ _ _ _ ?_ ?_,g.separate _ _ _ _ ?_ ?_,g.separate _ _ _ _ ?_ ?_⟩
  all_goals try unfold Stack.bytes
  all_goals omega

theorem Outside.refl (a : Region) (m : Arm64.Memory) : Outside a m m := fun _ _ => rfl

theorem FieldCall.build (scratch : Outside f.callee m n) (store : Stored a n k (encodeValue v)) :
    FieldCall f a m k v :=
  ⟨store.result,fun p hp hq => (store.frame p hq).trans (scratch p hp)⟩

theorem FieldCall.other (h : FieldCall f a m n v) (ok : b.Valid) (width : b.bytes = 32)
    (sp : f.callee.Disjoint b) (sep : a.Disjoint b) :
    residue n b.base = residue m b.base :=
  scalar_same ok width (fun p hp => h.unchanged p (fun q => sp p ⟨q,hp⟩) (fun q => sep p ⟨q,hp⟩))

theorem FieldCall.localOnly (h : FieldCall f a m n v) (g : f.Good)
    (inside : ∀ p, a.Contains p → f.area.Contains p) : Outside f.area m n :=
  fun p hp => h.unchanged p (mt (g.isolated.1 p) hp) (mt (inside p) hp)

theorem FieldCall.product (h : FieldCall f f.product m n v) (g : f.Good) :
    Outside f.area m n ∧ residue n f.inverse.base = residue m f.inverse.base :=
  ⟨h.localOnly g g.blocks.2.2.2.1,
    h.other g.blocks.2.1 rfl g.isolated.2.2.1 g.blocks.2.2.1⟩

theorem FieldCall.inverse (h : FieldCall f f.inverse m n v) (g : f.Good) :
    Outside f.area m n := h.localOnly g g.blocks.2.2.2.2.1

theorem Space.cached (s : Space r f) (hi : i < r.count)
    (store : Stored (slot r.dest i) m n (encodeValue pre))
    (val : residue m f.product.base = encodeValue pre)
    (arg : residue m (slot r.source i).base = encodeValue x) :
    residue n f.product.base = encodeValue pre ∧ residue n (slot r.source i).base = encodeValue x := by
  have g := s.good.blocks
  exact ⟨(store.frame.other g.1 rfl (fun p h => s.dst hi p ⟨h.1,g.2.2.2.1 p h.2⟩)).trans val,
    (scalar_same (s.valid.src hi) rfl (fun p hp => (store.output s.valid hi).1 p
      (s.valid.reads hi p hp))).trans arg⟩

theorem Advance.zero (s : Space r f) (hi : i < r.count)
    (store : Stored (slot r.dest i) m n (encodeValue pre))
    (val : residue n f.product.base = encodeValue pre) (zero : encodeValue x = 0) :
    Advance r f i pre x m n :=
  Advance.build s hi store (.refl _ _) (by rw [pushed,if_pos zero];exact val)

theorem Advance.nonzero (s : Space r f) (hi : i < r.count)
    (store : Stored (slot r.dest i) m n (encodeValue pre)) (nz : encodeValue x ≠ 0)
    (mul : FieldCall f f.inverse n k (pre*x))
    (save : Stored f.product k u (residue k f.inverse.base)) : Advance r f i pre x m u := by
  refine Advance.build s hi store ((mul.inverse s.good).trans
    (save.frame.widen s.good.blocks.2.2.2.1)) ?_
  rw [pushed,if_neg nz,save.result,mul.result]

theorem Retreat.zero (s : Space r f) (hi : i < r.count)
    (zero : encodeValue x = 0) (old : residue m f.inverse.base = encodeValue inv)
    (store : Stored (slot r.dest i) m n (encodeValue (0 : Fr))) : Retreat r f i pre x inv m n := by
  have preserved := store.frame.other s.good.blocks.2.1 rfl
    (fun p h => s.dst hi p ⟨h.1,s.good.blocks.2.2.2.2.1 p h.2⟩)
  exact Retreat.build s hi (.refl _ _) (by rw [outputAt,if_pos zero];exact store) (.refl _ _)
    (by rw [accumulated,if_pos zero,preserved,old])

theorem Space.resume (s : Space r f) (hi : i < r.count)
    (old : residue m f.inverse.base = encodeValue inv)
    (arg : residue m (slot r.source i).base = encodeValue x)
    (mul : FieldCall f f.product m n (pre*inv))
    (save : Stored (slot r.dest i) n k (residue n f.product.base)) :
    residue k f.inverse.base = encodeValue inv ∧ residue k (slot r.source i).base = encodeValue x := by
  have kept := save.frame.other s.good.blocks.2.1 rfl
    (fun p h => s.dst hi p ⟨h.1,s.good.blocks.2.2.2.2.1 p h.2⟩)
  have prod := mul.product s.good
  have stable := (prod.1.stable s.apart.2).trans (save.output s.valid hi).1
  exact ⟨kept.trans (prod.2.trans old),
    (scalar_same (s.valid.src hi) rfl (fun p hp => stable p (s.valid.reads hi p hp))).trans arg⟩

theorem Retreat.nonzero (s : Space r f) (hi : i < r.count) (nz : encodeValue x ≠ 0)
    (mul : FieldCall f f.product m n (pre*inv))
    (save : Stored (slot r.dest i) n k (residue n f.product.base))
    (acc : FieldCall f f.product k u (inv*x))
    (copy : Stored f.inverse u w (residue u f.product.base)) :
    Retreat r f i pre x inv m w := by
  refine Retreat.build s hi (mul.product s.good).1 ?_
    ((acc.product s.good).1.trans (copy.frame.widen s.good.blocks.2.2.2.2.1)) ?_
  · rw [outputAt,if_neg nz,← mul.result];exact save
  · rw [accumulated,if_neg nz,copy.result,acc.result]

end Crypto.Kzg.BatchInverse
