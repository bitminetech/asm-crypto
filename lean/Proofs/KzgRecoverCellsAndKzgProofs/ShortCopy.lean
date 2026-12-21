import Proofs.KzgRecoverCellsAndKzgProofs.ShortCall
import Proofs.KzgRecoverCellsAndKzgProofs.Transfer

import Proofs.KzgVerifyCellKzgProofBatch.TotalCopy

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Short
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.BatchInverse (slot residue scalar_same load_same)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.Fft (cells)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (CosetEvals)
open Table (Room)
open Arena (area Area Impact usable)
open Pipeline (absent)
open Factor (coeff)

variable {l : Layout} {v : Input} {k : Stack} {a b : Area} {i j : Nat}
  {m n t : Arm64.Memory} {ys : List CosetEvals} {p : Array Fr} {x : Fr}

open Transfer (Fits Copied)
open Crypto.Kzg.VerifyCellKzgProofBatch.Totals (copied)

theorem copiedBytes {p q : Address} (fit : Fits p q 32) (m : Arm64.Memory) :
    Copied p q 32 m (copied m p q) := by
  have h := Transfer.moved (n := 4) fit m
  rw [Crypto.BlsG1Neg.copied_words_memory 4 m p q fit.srcValid fit.dstValid fit.separate] at h
  exact h

theorem copiedScalar {p q : Address} (h : Copied p q 32 m n) : residue n q = residue m p := by
  simpa using h.scalar 0 (by decide)

def source (l : Layout) (v : Input) (j : Nat) := slot (area l v .reduced) (reverse j)

theorem sourceFits (r : Room l v k) (j : Nat) :
    Fits (source l v j).base (area l v .factor).base 32 := by
  have root := (usable r.space.valid r.ready .reduced).valid
  have lt := bound j
  have h : 32 * reverse j + 32 ≤ (area l v .reduced).bytes := by change _ ≤ 4096; omega
  have inside : Within (source l v j) (area l v .reduced) := regionSlice_inside _ _ _ root h
  exact ⟨regionSlice_valid _ _ _ root h,(usable r.space.valid r.ready .factor).valid,
    fun q hit => Arena.separate r.space.valid r.ready (a := .reduced) (b := .factor) (by decide)
      q ⟨inside q hit.1,hit.2⟩,by decide⟩

theorem leadFits (r : Room l v k) (hi : i < 64) :
    Fits (digit l v i).base (digit l v (i+1)).base 32 :=
  ⟨(valid r hi.le).1,(valid r hi).1,separate r hi.le hi (by omega),by decide⟩

theorem readRoot (r : Room l v k) (h : Arena.Reduced l v m)
    (move : Copied (source l v j).base (area l v .factor).base 32 m n) :
    residue n (area l v .factor).base = encodeValue (Vanishing.root j) ∧ Impact l v k .factor m n :=
  ⟨(copiedScalar move).trans (entry h j),⟨fun q _ _ miss => move.frame (sourceFits r j) q miss⟩⟩

theorem lead (r : Room l v k) (hi : i < 64) (size : p.size = i+1) (digits : Holds l v p m)
    (move : Copied (digit l v i).base (digit l v (i+1)).base 32 m n) :
    Partial l v p x i n ∧ Impact l v k .short m n := by
  have one : Launch l v k m m := ⟨r,fun _ _ => rfl⟩
  have f := one.changed hi (move.frame (leadFits r hi))
  refine ⟨?_,f.1⟩
  have eq : value l v n (i+1) = value l v m i := copiedScalar move
  have h := digits.lead (n := n) (x := x) (k := k) (by omega) (by omega)
  rw [size,Nat.add_sub_cancel] at h
  exact h f eq

theorem init {addr : Address} (r : Room l v k) (ok : Fits addr (digit l v 0).base 32)
    (one : residue m addr = encodeValue Fr.one)
    (move : Copied addr (digit l v 0).base 32 m n) :
    Holds l v (polynomial v 0) n ∧ Impact l v k .short m n :=
  ⟨Holds.one ((copiedScalar move).trans one),
    ((Launch.changed (l := l) (v := v) (k := k) (i := 0) (m := m) (n := m)
      ⟨r,fun _ _ => rfl⟩ (by decide) (move.frame ok))).1⟩

#print axioms copiedBytes
#print axioms copiedScalar
#print axioms sourceFits
#print axioms leadFits
#print axioms readRoot
#print axioms lead
#print axioms init
end Crypto.Kzg.RecoverCellsAndKzgProofs.Short
