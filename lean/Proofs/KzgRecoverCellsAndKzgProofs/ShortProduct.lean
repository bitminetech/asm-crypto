import Proofs.KzgRecoverCellsAndKzgProofs.ShortFrame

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

open Factor (product productSize leading middle constant)
open EthLib.Cryptography.Montgomery

def Holds (l : Layout) (v : Input) (p : Array Fr) (m : Arm64.Memory) :=
  ∀ i < p.size, value l v m i = encodeValue (coeff p i)

def Partial (l : Layout) (v : Input) (p : Array Fr) (x : Fr) (k : Nat) (m : Arm64.Memory) :=
  ∀ i ≤ p.size, value l v m i = encodeValue (if i ≤ k then coeff p i else coeff (product p x) i)

theorem Holds.one (h : value l v m 0 = encodeValue Fr.one) :
    Holds l v (polynomial v 0) m := by
  rw [start]
  intro i lt
  change i < 1 at lt
  rw [show i = 0 by omega]
  exact h

theorem Holds.keep (h : Holds l v p m) (r : Room l v k) (size : p.size ≤ 65)
    (f : Impact l v k a m n) (ne : a ≠ .short) : Holds l v p n :=
  fun _ lt => (stable r f ne (by omega)).trans (h _ lt)

theorem Holds.lead (h : Holds l v p m) (pos : 0 < p.size) (hi : p.size ≤ 64)
    (f : Changed l v k p.size m n) (copy : value l v n p.size = value l v m (p.size - 1)) :
    Partial l v p x (p.size - 1) n := by
  intro i lt
  split
  · next low => exact (f.2 i (by omega) (by omega)).trans (h i (by omega))
  · next high =>
    rw [show i = p.size by omega,leading x pos,copy]
    exact h _ (by omega)

theorem Partial.keep (h : Partial l v p x i m) (r : Room l v k) (size : p.size ≤ 64)
    (f : Impact l v k a m n) (ne : a ≠ .short) : Partial l v p x i n :=
  fun _ lt => (stable r f ne (by omega)).trans (h _ lt)

theorem Partial.current (h : Partial l v p x i m) (hi : i < p.size) :
    value l v m i = encodeValue (coeff p i) := by
  rw [h i (by omega),if_pos (Nat.le_refl i)]

theorem Partial.prior (h : Partial l v p x i m) (hi : i < p.size) :
    value l v m (i-1) = encodeValue (coeff p (i-1)) := by
  rw [h _ (by omega),if_pos (by omega)]

theorem Partial.descend (h : Partial l v p x i m) (lo : 0 < i) (hi : i < p.size)
    (bound : p.size ≤ 64) (f : Changed l v k i m n)
    (sub : value l v n i = encodeValue (coeff p (i-1) - coeff p i * x)) :
    Partial l v p x (i-1) n := by
  intro j lt
  by_cases eq : i = j
  · subst j
    rw [if_neg (by omega),middle x lo hi,Fr.mul_comm x,sub]
  · rw [f.2 _ (by omega) eq,h j lt]
    have e : j ≤ i ↔ j ≤ i-1 := by omega
    simp only [e]

theorem Partial.finish (h : Partial l v p x 0 m) (pos : 0 < p.size) (bound : p.size ≤ 64)
    (f : Changed l v k 0 m n)
    (neg : value l v n 0 = encodeValue (-(coeff p 0 * x))) :
    Holds l v (product p x) n := by
  intro j lt
  rw [productSize] at lt
  by_cases eq : j = 0
  · subst j
    rw [constant x pos,Fr.mul_comm x,neg]
  · rw [f.2 _ (by omega) (Ne.symm eq),h j (by omega),if_neg (by omega)]

#print axioms Holds.one
#print axioms Holds.keep
#print axioms Holds.lead
#print axioms Partial.keep
#print axioms Partial.current
#print axioms Partial.prior
#print axioms Partial.descend
#print axioms Partial.finish
end Crypto.Kzg.RecoverCellsAndKzgProofs.Short
