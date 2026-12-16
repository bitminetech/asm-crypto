import Proofs.KzgInterpolate.Reference
import Proofs.KzgDomain.Qualified.ARMValue

set_option autoImplicit false
namespace Crypto.Kzg.Interpolate
open Crypto.Baseline (Address Region)
open Crypto.Kzg.RootsOfUnity (Prefix outputRegion)
open Crypto.KzgBitReversal (address address_in_arena)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Kzg.BatchInverse (words)

structure Buffers (r a : Region) (m t : Arm64.Memory) : Prop where
  reordered : Fft.Reversed r m t 6
  roots : Prefix t a.base 64 64

variable {p q : Address} {m u t : Arm64.Memory}

theorem carry (v : (outputRegion p 64).Valid) (w : (outputRegion q 64).Valid)
    (h : Fft.Reversed (outputRegion p 64) m u 6 ∧ Prefix u q 64 64)
    (same : ∀ z, (outputRegion p 64).Contains z ∨ (outputRegion q 64).Contains z →
      t.cells z = u.cells z) :
    Buffers (outputRegion p 64) (outputRegion q 64) m t := by
  refine ⟨Eq.trans ?_ h.1,prefix_cells w h.2 (fun z hz => same z (.inr hz))⟩
  funext i j
  exact read8_of_cell _ (same _ (.inl
    (address_in_arena (bits := 6) (stride := 32) (base := p) v i j)))

theorem Buffers.answer {r a : Region} (h : Buffers r a m t) (c : Fft.Canonical r m 64) :
    Fft.reference (words r t 0 64) (words a t 0 64) true = coefficients (words r m 0 64) :=
  result h.reordered c h.roots

end Crypto.Kzg.Interpolate
