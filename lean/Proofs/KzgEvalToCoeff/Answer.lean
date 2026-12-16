import Proofs.KzgEvalToCoeff.Buffers

set_option autoImplicit false
namespace Crypto.Kzg.EvalToCoeff
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchInverse (words words_same)
open Crypto.Kzg.RootsOfUnity (outputRegion Prefix)
open Crypto.HMACSHA256 (regionSlice_inside)

structure Answer (r a : Region) (m t : Arm64.Memory) : Prop where
  coefficients : words r t 0 4096 = reference (words r m 0 4096)
  roots : Prefix t a.base 4096 4096

theorem answer_of_cells {p q : Address} {m u t : Arm64.Memory}
    (v : (outputRegion p 4096).Valid) (w : (outputRegion q 4096).Valid)
    (vals : words (outputRegion p 4096) u 0 4096 = reference (words (outputRegion p 4096) m 0 4096))
    (roots : Prefix u q 4096 4096)
    (same : ∀ z, (outputRegion p 4096).Contains z ∨ (outputRegion q 4096).Contains z →
      t.cells z = u.cells z) :
    Answer (outputRegion p 4096) (outputRegion q 4096) m t := by
  refine ⟨Eq.trans ?_ vals,prefix_cells w roots (fun z hz => same z (.inr hz))⟩
  apply words_same v 0 _ (by change 32*(0+4096) ≤ 32*4096;decide)
  intro j _ hj z hit
  apply same z
  exact .inl (regionSlice_inside _ (32*j) 32 v (by change 32*j+32 ≤ 32*4096;omega) z hit)

end Crypto.Kzg.EvalToCoeff
