import Proofs.KzgVerifyCellKzgProofBatch.ScaleField
import Proofs.KzgVerifyCellKzgProofBatch.LinearScaled

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Scaling
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open EthLib.Cryptography.Kzg (CosetEvals)
open EthLib.Cryptography.Bls (Fr)
open BatchInverse (words residue slot scalar_same)
open FrInverse (encodeValue encoded_canonical)
open Table (Room)
open CellRow (make)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

open Accumulator (temporary temporary_info temporary_point temporary_column)

variable {l : Layout} {v : Input} {a : Values} {es : Array CosetEvals}
  {k : Stack} {m n t : Arm64.Memory} {i j : Nat}

structure Progress (l : Layout) (v : Input) (a : Values) (es : Array CosetEvals)
    (i : Nat) (m : Arm64.Memory) : Prop where
  source : Accumulator.Source l v a es v.commitments.size m
  bound : i ≤ v.commitments.size
  exp : residue m (exponent l v).base = 64
  written : ∀ j (hi : j < a.scaled.size), j < i → residue m (cell l v j).base = encodeValue a.scaled[j]

theorem width (b : Accumulator.Batch a v es) : a.scaled.size = v.commitments.size := by
  simp [Values.scaled,b.powers,b.shifts]

theorem Progress.complete (h : Progress l v a es v.commitments.size m) :
    ∀ j (hi : j < a.scaled.size), residue m (cell l v j).base = encodeValue a.scaled[j] :=
  fun j hi => h.written j hi (hi.trans_eq (width h.source.batch))

theorem start (r : Room l v k) (src : Accumulator.Source l v a es v.commitments.size m)
    (exp : residue t (exponent l v).base = 64)
    (kept : ∀ q, (l.scratch v).Contains q → ¬(exponent l v).Contains q → t.cells q = m.cells q) :
    Progress l v a es 0 t := by
  have col (z : Nat) (low : z < 10) : Unchanged m t (Columns.area l v z) := fun q hit =>
    kept q ((Columns.usable r.space.valid r.ready z (by omega)).inside q hit)
      (fun bad => exponent_column r z low q ⟨bad,hit⟩)
  exact ⟨src.move r (Nat.le_refl _) (col 5 (by decide)) (col 7 (by decide))
    (fun _ ge lt => by omega),Nat.zero_le _,exp,fun _ _ lt => by omega⟩

theorem Progress.move (h : Progress l v a es i m) (r : Room l v k)
    (kept : ∀ q, (l.scratch v).Contains q → ¬(temporary l v).Contains q → t.cells q = m.cells q) :
    Progress l v a es i t := by
  have col (z : Nat) (low : z < 10) : Unchanged m t (Columns.area l v z) := fun q hit =>
    kept q ((Columns.usable r.space.valid r.ready z (by omega)).inside q hit)
      (fun bad => temporary_column r z low q ⟨bad,hit⟩)
  refine ⟨h.source.move r (Nat.le_refl _) (col 5 (by decide)) (col 7 (by decide))
    (fun _ ge lt => by omega),h.bound,?_,?_⟩
  · have e := exponent_info r
    exact (scalar_same e.1.valid rfl (fun q hit => kept q (e.1.inside q hit)
      (fun bad => e.2 q ⟨hit,bad⟩))).trans h.exp
  · intro j hi lt
    have f := location r (lt.trans_le h.bound)
    exact (scalar_same f.1 rfl (fun q hit => col 8 (by decide) q (f.2 q hit))).trans
      (h.written j hi lt)

#print axioms width
#print axioms start
#print axioms Progress.complete
#print axioms Progress.move
end Crypto.Kzg.VerifyCellKzgProofBatch.Scaling
