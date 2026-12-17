import Proofs.KzgFk20.Progress
import Proofs.KzgG1Fft.Prelude

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.Fk20
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Outside scalar_same)
open Crypto.Kzg.RootsOfUnity (outputRegion element element_valid element_contains)
open Crypto.KzgBitReversal (entries arena address_in_arena)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {r : Request} {f : Stack} {st : TrustedSetup} {e : Nat}
  {m n t u k : Arm64.Memory} {p : Address}

theorem child_preserves (l : Layout r f) (h : Outside f.callee n t) :
    Preserved r f n t ∧ Still r n t :=
  ⟨(Fk20.Outside.frame h).keep l (fun _ hp => False.elim hp),
   .of_stack l (fun q hit => h q (mt (l.child q) hit))⟩

structure Tabled (r : Request) (st : TrustedSetup) (m n : Arm64.Memory) : Prop where
  data : Building r st m n 128
  table : RootsOfUnity.Prefix n r.roots.base 128 128

theorem Tabled.move (a : Tabled r st m n) (v : r.Valid) (same : Still r n t) :
    Tabled r st m t := by
  refine ⟨a.data.move v (Nat.le_refl _) same,?_⟩
  intro i hi
  have valid : (outputRegion r.roots.base 128).Valid := v.roots
  exact (scalar_same (m := t) (n := n) (element_valid valid hi) rfl
    (fun q hq => same q (.inr (.inl (v.roots_inside _ (element_contains valid hi hq)))))).trans (a.table i hi)

theorem Tabled.inputs (a : Tabled r st m n) (len : n.read64 p = 128#64) :
    (r.fft p).Inputs n := a.data.points.fft a.table len

structure Transformed (r : Request) (st : TrustedSetup) (m t : Arm64.Memory) : Prop where
  cells : Cells r m t
  transform : ∀ u, G1Fft.Reversed r.points t u 7 → Ready r st m u

theorem Tabled.fft (a : Tabled r st m n) (v : r.Valid)
    (same : Keeps r n t r.points.Contains) (result : (r.fft p).Result n t) :
    Transformed r st m t :=
  ⟨same.cells v a.data.output (fun q hq => .inl (v.points_inside q hq)),
    fun _ => a.data.points.finish a.table result⟩

theorem Transformed.move (a : Transformed r st m t) (v : r.Valid) (same : Still r t k) :
    Transformed r st m k := by
  refine ⟨same.cells v a.cells,?_⟩
  intro u rev
  apply a.transform
  have eq : entries (bits := 7) (stride := 144) r.points.base k.read8 =
      entries r.points.base t.read8 := by
    funext i j
    have valid : (arena r.points.base 7 144).Valid := v.points
    have hit := address_in_arena valid i j
    have cell := same _ (.inr (.inl (v.points_inside _ hit)))
    simp only [entries,Arm64.Memory.read8,cell]
  unfold G1Fft.Reversed at *
  rw [rev]
  exact congrArg _ eq

theorem Transformed.encode (a : Transformed r st m t) (v : r.Valid)
    (same : Keeps r t u r.points.Contains) (rev : G1Fft.Reversed r.points t u 7) :
    Encoding r st m u u 0 :=
  Encoding.start (a.transform u rev) (same.cells v a.cells (fun q hq => .inl (v.points_inside q hq)))

#print axioms Tabled.move
#print axioms Transformed.move
end Crypto.Kzg.Fk20
