import Proofs.KzgInterpolate.Semantics

set_option autoImplicit false
namespace Crypto.Kzg.Interpolate
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (words words_same residue)
open Crypto.Kzg.RootsOfUnity (outputRegion)
open Crypto.Kzg.QuotientInDomain (get_words)
open Crypto.HMACSHA256 (regionSlice_inside)

theorem ScaledInput.finish {p q : Address} {b k : Region} {m u v t : Arm64.Memory}
    (h : ScaledInput (outputRegion p 64) (outputRegion q 64) b k m u)
    (op : Shifted (outputRegion p 64) (residue m b.base) u v)
    (poly : (outputRegion p 64).Valid) (table : (outputRegion q 64).Valid)
    (slot : k.Valid) (size : 32 ≤ k.bytes)
    (data : ∀ z, (outputRegion p 64).Contains z → t.cells z = v.cells z)
    (keep : ∀ z, (outputRegion q 64).Contains z ∨ k.Contains z → t.cells z = u.cells z) :
    Complete (outputRegion p 64) (outputRegion q 64) b k m t := by
  apply ScaledInput.complete h _ table slot size keep
  have same : words (outputRegion p 64) t 0 64 = words (outputRegion p 64) v 0 64 := by
    apply words_same poly 0 _ (by change 32*(0+64) ≤ 32*64;decide)
    intro j _ hj z hit
    exact data z (regionSlice_inside _ (32*j) 32 poly (by change 32*j+32 ≤ 32*64;omega) z hit)
  intro i hi
  have eq := congrArg (fun l : List Nat => l[i]?) same
  simp only [List.getElem?_eq_getElem (by simpa [BatchInverse.words_length] using hi :
      i < (words (outputRegion p 64) t 0 64).length),
    List.getElem?_eq_getElem (by simpa [BatchInverse.words_length] using hi :
      i < (words (outputRegion p 64) v 0 64).length),Option.some.injEq] at eq
  rw [get_words _ _ _ _ _ hi,get_words _ _ _ _ _ hi,Nat.zero_add] at eq
  exact eq.trans (op i hi)
end Crypto.Kzg.Interpolate
