import Proofs.Secp256k1Verify.PointMemory
import Proofs.Secp256k1Verify.BufferUpdate

namespace Crypto.Secp256k1.Verify

theorem BufferUpdate.point {m n sp depth off len q}
    (h : BufferUpdate m n sp depth off len) (k : Nat) (fit : k + 96 ≤ 832)
    (away : k + 96 ≤ off ∨ off + len ≤ k)
    (c : Coordinates m (sp + BitVec.ofNat 64 k) q) :
    Coordinates n (sp + BitVec.ofNat 64 k) q := by
  constructor
  · rw [h.word k (by omega) (by omega),c.x]
  · have e := c.y
    rw [BitVec.add_assoc] at e ⊢
    have eq : BitVec.ofNat 64 k + 32#64 = BitVec.ofNat 64 (k + 32) := (BitVec.ofNat_add _ _).symm
    rw [eq] at e ⊢
    rw [h.word _ (by omega) (by omega),e]
  · have e := c.z
    rw [BitVec.add_assoc] at e ⊢
    have eq : BitVec.ofNat 64 k + 64#64 = BitVec.ofNat 64 (k + 64) := (BitVec.ofNat_add _ _).symm
    rw [eq] at e ⊢
    rw [h.word _ (by omega) (by omega),e]

end Crypto.Secp256k1.Verify
