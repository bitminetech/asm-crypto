import Proofs.KzgInterpolate.Buffers

set_option autoImplicit false
namespace Crypto.Kzg.Interpolate
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchInverse (words words_same)
open Crypto.Kzg.RootsOfUnity (outputRegion Prefix)
open Crypto.HMACSHA256 (regionSlice_inside)

structure Answer (r a : Region) (m t : Arm64.Memory) : Prop where
  coefficients : words r t 0 64 = coefficients (words r m 0 64)
  roots : Prefix t a.base 64 64

theorem answer_of_cells {p q : Address} {m u t : Arm64.Memory}
    (v : (outputRegion p 64).Valid) (w : (outputRegion q 64).Valid)
    (vals : words (outputRegion p 64) u 0 64 = coefficients (words (outputRegion p 64) m 0 64))
    (roots : Prefix u q 64 64)
    (same : ∀ z, (outputRegion p 64).Contains z ∨ (outputRegion q 64).Contains z →
      t.cells z = u.cells z) :
    Answer (outputRegion p 64) (outputRegion q 64) m t := by
  refine ⟨Eq.trans ?_ vals,prefix_cells w roots (fun z hz => same z (.inr hz))⟩
  apply words_same v 0 _ (by change 32*(0+64) ≤ 32*64;decide)
  intro j _ hj z hit
  apply same z
  exact .inl (regionSlice_inside _ (32*j) 32 v (by change 32*j+32 ≤ 32*64;omega) z hit)

end Crypto.Kzg.Interpolate
