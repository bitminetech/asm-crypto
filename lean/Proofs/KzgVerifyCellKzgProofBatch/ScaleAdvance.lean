import Proofs.KzgVerifyCellKzgProofBatch.ScaleProgress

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

variable (h : Progress l v a es i m) (lt : i < v.commitments.size)
include h lt

theorem Progress.pow (value : toLE 32 (residue n (temporary l v).base) =
    FrPow.referenceBytes (toLE 32 (residue m (Shifts.cell l v i).base))
      (toLE 32 (residue m (exponent l v).base))) :
    residue n (temporary l v).base =
      encodeValue ((a.shifts[i]'(lt.trans_eq h.source.batch.shifts.symm)) ^ (Fr.ofNat 64)) :=
  raised (h.source.shift i (lt.trans_eq h.source.batch.shifts.symm)) h.exp value

theorem Progress.advance (r : Room l v k)
    (written : residue t (cell l v i).base =
      encodeValue ((a.powers[i]'(lt.trans_eq h.source.batch.powers.symm)) *
        ((a.shifts[i]'(lt.trans_eq h.source.batch.shifts.symm)) ^ (Fr.ofNat 64))))
    (stable : ∀ q, (l.scratch v).Contains q → ¬(cell l v i).Contains q → t.cells q = m.cells q) :
    Progress l v a es (i+1) t := by
  have dest := location r lt
  have col (z : Nat) (low : z < 8) : Unchanged m t (Columns.area l v z) :=
    fun q hit => stable q ((Columns.usable r.space.valid r.ready z (by omega)).inside q hit) (fun bad => Columns.separate r.space.valid r.ready low (by decide)
      q ⟨hit,dest.2 q bad⟩)
  refine ⟨h.source.move r (Nat.le_refl _) (col 5 (by decide)) (col 7 (by decide))
    (fun _ ge last => by omega),lt,?_,?_⟩
  · exact (scalar_same (exponent_info r).1.valid rfl (fun q hit => stable q ((exponent_info r).1.inside q hit)
      (fun bad => exponent_column r 8 (by decide) q ⟨hit,dest.2 q bad⟩))).trans h.exp
  · intro j hi small
    by_cases eq : j = i
    · subst j
      simp only [Values.scaled,Array.getElem_zipWith]
      exact written
    · have less : j < i := by omega
      exact (scalar_same (location r (less.trans lt)).1 rfl (fun q hit => stable q
        ((Columns.usable r.space.valid r.ready 8 (by decide)).inside q ((location r (less.trans lt)).2 q hit))
        (fun bad => separate r less lt q ⟨hit,bad⟩))).trans (h.written j hi less)

#print axioms Progress.pow
#print axioms Progress.advance
end Crypto.Kzg.VerifyCellKzgProofBatch.Scaling
