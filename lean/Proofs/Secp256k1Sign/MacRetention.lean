import Proofs.Secp256k1Sign.SeedPlacement
import Proofs.Secp256k1Sign.MacText

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)

set_option maxHeartbeats 1800000
variable {m n : Memory} {sp reg len : BitVec 64} {kind : HeaderKind} {c : Mac} {key : Bool}

theorem MacStep.outside (h : MacStep m n sp kind reg len c key) (p : BitVec 64)
    (away : ¬ MacCell sp p) : n.cells p = m.cells p := by
  apply h.kept
  unfold MacCell at away
  omega

theorem MacStep.signing (h : MacStep m n sp kind reg len c key)
    (hi : sp.toNat + 1000 ≤ 2^64) {d e : Nat} (frame : SigningFrame m sp d e) :
    SigningFrame n sp d e := by
  apply frame.keep
  intro i span
  apply h.outside
  unfold MacCell
  bv_omega

theorem MacStep.text (h : MacStep m n sp kind reg len c key)
    {base : BitVec 64} {length : Nat} (clear : MacClear sp base length) :
    Crypto.ARM64.Imported.CellsOnRange n m base length :=
  fun i hi => h.outside _ (clear i hi)

end Crypto.Secp256k1.Sign
