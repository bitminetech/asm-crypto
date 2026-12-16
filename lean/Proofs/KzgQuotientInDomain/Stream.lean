import Proofs.KzgQuotientInDomain.Request

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.BatchInverse (slot words words_same residue scalar_same)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

def Stream (a : Region) (m : Arm64.Memory) (i : Nat) (xs : List Fr) :=
  words a m i xs.length = xs.map encodeValue

def Holds (a : Region) (m n : Arm64.Memory) :=
  ∀ p, a.Contains p → n.cells p = m.cells p

def Prefix (a : Region) (i : Nat) (m n : Arm64.Memory) :=
  ∀ j, j < i → residue n (slot a j).base = residue m (slot a j).base

variable {a : Region} {i : Nat} {x : Fr} {xs : List Fr} {m n k : Arm64.Memory}

theorem Stream.cons : Stream a m i (x::xs) ↔
    residue m (slot a i).base = encodeValue x ∧ Stream a m (i+1) xs := by
  simp only [Stream,List.length_cons,words,List.map_cons,List.cons.injEq]

theorem Stream.head (s : Stream a m i (x::xs)) : residue m (slot a i).base = encodeValue x :=
  Stream.cons.mp s |>.1

theorem Stream.tail (s : Stream a m i (x::xs)) : Stream a m (i+1) xs :=
  Stream.cons.mp s |>.2

theorem Holds.trans (h : Holds a m n) (g : Holds a n k) : Holds a m k :=
  fun p hp => (g p hp).trans (h p hp)

theorem Holds.residue_eq (h : Holds a m n) (v : a.Valid) (w : a.bytes = 32) :
    residue n a.base = residue m a.base := scalar_same v w h

theorem Stream.keep (s : Stream a m i xs) (v : a.Valid) (len : 32*(i+xs.length) ≤ a.bytes)
    (h : Holds a m n) : Stream a n i xs := by
  apply Eq.trans _ s
  apply words_same v _ _ len
  intro j _ hj p hp
  exact h p (regionSlice_inside _ _ _ v (by omega) p hp)

theorem Prefix.cons (h : Prefix a (i+1) n k) (first : Prefix a i m n) : Prefix a i m k :=
  fun j hj => (h j (by omega)).trans (first j hj)

theorem Prefix.store (v : a.Valid) (fits : 32*i+32 ≤ a.bytes)
    (h : ∀ p, a.Contains p → ¬(slot a i).Contains p → n.cells p = m.cells p) :
    Prefix a i m n := by
  intro j hj
  exact scalar_same (a := slot a j) (regionSlice_valid _ _ _ v (by omega)) rfl
    (fun p hp => h p (regionSlice_inside _ _ _ v (by omega) p hp)
      (fun hi => regionSlices_disjoint a _ _ _ _ v (by omega) fits p ⟨hp,hi⟩))

theorem Stream.finish (s : Stream a k (i+1) xs) (h : Prefix a (i+1) n k)
    (f : residue n (slot a i).base = encodeValue x) : Stream a k i (x::xs) :=
  Stream.cons.mpr ⟨(h i (by omega)).trans f,s⟩

end Crypto.Kzg.QuotientInDomain
