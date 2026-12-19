import Proofs.Secp256k1Sign.Stable
import Proofs.Secp256k1Sign.MacRight

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.ARM64.Imported (write64_cells_outside cells_write8_outside)

set_option maxHeartbeats 2300000

variable {m n : Memory} {sp : BitVec 64} {depth : Nat}

theorem stable_header (space : Space sp depth) (kind : HeaderKind) (reg len : BitVec 64) :
    Stable m (prepareMac kind m sp reg len) sp depth := by
  intro p away
  rw [space.work_eq] at away
  have bound := space.upper
  unfold prepareMac
  rw [write64_cells_outside _ _ _ _ (by bv_omega),write64_cells_outside _ _ _ _ (by bv_omega)]
  split
  · exact cells_write8_outside _ _ _ _ (by bv_omega)
  · rfl

theorem MacStep.stable {kind reg len c key} (h : MacStep m n sp kind reg len c key)
    (space : Space sp depth) (fit : 896 ≤ depth) : Stable m n sp depth := by
  intro p away
  rw [space.work_eq] at away
  have := space.lower
  exact h.kept p (by omega)

end Crypto.Secp256k1.Sign
