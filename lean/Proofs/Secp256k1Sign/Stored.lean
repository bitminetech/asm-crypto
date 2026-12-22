import Proofs.ModularAdd.ARMMemory
import Proofs.P256ModPow.WordBits
import Proofs.HMACSHA256.ARM64Memory
import Proofs.Secp256k1Sign.Operand

namespace Crypto.Secp256k1.Sign
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.P256.ModPow (limbAt)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure Stored (m t : Arm64.Memory) (p : BitVec 64) (v : Nat) : Prop where
  value : (readLimbs t p).value = v
  outside : ∀ q, 32 ≤ (q - p).toNat → t.cells q = m.cells q
  permissions : t.perm = m.perm

theorem store_limbs {m t : Arm64.Memory} {p : BitVec 64} {w : Words}
    (written : t = writeWords m p (limbAt w) 4) : Stored m t p w.value := by
  subst t
  refine ⟨?_,fun q h => writeWords_outside _ _ _ _ _ h,?_⟩
  · have word := writeWords_word m p (limbAt w) 4
    have lo := word 0 (by decide) (by decide)
    have ml := word 1 (by decide) (by decide)
    have mh := word 2 (by decide) (by decide)
    have hi := word 3 (by decide) (by decide)
    simp [limbAt] at lo ml mh hi
    simp [readLimbs,lo,ml,mh,hi]
  · funext q
    simp

theorem store_operand {m t : Arm64.Memory} {p : BitVec 64} {w : Words} {v : Nat}
    (written : t = writeWords m p (limbAt w) 4) (h : w.value = (operand v).val) :
    Stored m t p (operand v).val ∧ 0 < (readLimbs t p).value ∧
      (readLimbs t p).value < EthLib.Cryptography.Secp256k1.Fn.modulus := by
  have placed := store_limbs written
  rw [h] at placed
  rw [placed.value]
  exact ⟨placed,operand_bounds v⟩

end Crypto.Secp256k1.Sign
