import Proofs.Secp256k1LiftX.Output

namespace Crypto.Secp256k1.LiftX

open Crypto.Baseline (Region)
open Crypto.P256.PointLoad (read_limbs_on)

theorem pointBytes_eq {m n : Arm64.Memory} {r : Region}
    (valid : r.Valid) (size : r.bytes = 96)
    (same : ∀ p, r.Contains p → m.cells p = n.cells p) :
    pointBytes m r.base = pointBytes n r.base := by
  have x := read_limbs_on valid same 0 (by omega)
  have y := read_limbs_on valid same 32 (by omega)
  have z := read_limbs_on valid same 64 (by omega)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at x
  unfold pointBytes
  rw [x,y,z]

end Crypto.Secp256k1.LiftX
