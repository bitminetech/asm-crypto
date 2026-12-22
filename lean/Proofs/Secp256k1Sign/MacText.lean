import Proofs.Secp256k1Sign.MacAccess
import Proofs.ARM64.ImportedMemoryLocality

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.ARM64.Imported (CellsOnRange write64_cells_outside cells_write8_outside)

set_option maxHeartbeats 1800000

def MacClear (sp base : BitVec 64) (length : Nat) :=
  ∀ i, i < length → ¬ MacCell sp (base + BitVec.ofNat 64 i)

theorem mac_text {m n : Memory} {kind : HeaderKind} {sp reg len : BitVec 64} {c : Mac}
    (upper : sp.toNat + 424 ≤ 2^64)
    (output : MacOutput (prepareMac kind m sp reg len) n sp c)
    {base : BitVec 64} {length : Nat} (apart : MacClear sp base length) :
    CellsOnRange n m base length := by
  intro i hi
  have clear := apart i hi
  unfold MacCell at clear
  have safe : MacUntouched sp (base + BitVec.ofNat 64 i) := by unfold MacUntouched;omega
  rw [output.kept _ safe]
  unfold prepareMac
  rw [write64_cells_outside _ _ _ _ (by bv_omega),write64_cells_outside _ _ _ _ (by bv_omega)]
  split
  · exact cells_write8_outside _ _ _ _ (by bv_omega)
  · rfl

end Crypto.Secp256k1.Sign
