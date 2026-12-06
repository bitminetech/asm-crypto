import Reference.Ed25519PublicKey
import Std.Tactic.BVDecide

namespace Crypto.Ed25519.PublicKey

/-- The point held after the first `processed` of `total` bits. -/
def prefixPoint (point : ExtendedPoint) (scalar total processed : Nat) : ExtendedPoint :=
  scalarMul point processed (scalar / 2 ^ (total - processed))

theorem prefixPoint_initial (point : ExtendedPoint) (scalar total : Nat) :
    prefixPoint point scalar total 0 = neutral := rfl

theorem prefixPoint_next (point : ExtendedPoint) (scalar total n : Nat) (step : n < total) :
    let bit := scalar / 2 ^ (total - (n + 1)) % 2
    let doubled := double (prefixPoint point scalar total n)
    prefixPoint point scalar total (n + 1) = if bit = 1 then add doubled point else doubled := by
  have power : 2 ^ (total - (n + 1)) * 2 = 2 ^ (total - n) := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  simp only [prefixPoint, scalarMul, Nat.div_div_eq_div_mul, power]

theorem prefixPoint_complete (point : ExtendedPoint) (scalar total : Nat) :
    prefixPoint point scalar total total = scalarMul point total scalar := by
  simp [prefixPoint]

theorem xorMaskSelect (old new mask : BitVec 64) (bit : Bool)
    (form : mask = if bit then -1 else 0) :
    old ^^^ ((old ^^^ new) &&& mask) = if bit then new else old := by
  subst mask
  cases bit
  · simp
  · change old ^^^ ((old ^^^ new) &&& BitVec.allOnes 64) = new
    rw [BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem pruneScalar_lowBits (digest : Vector UInt8 64) :
    pruneScalar digest % 8 = 0 := by
  dsimp [pruneScalar]
  omega

theorem pruneScalar_bounds (digest : Vector UInt8 64) :
    2 ^ 254 ≤ pruneScalar digest ∧ pruneScalar digest < 2 ^ 255 := by
  dsimp [pruneScalar]
  omega

end Crypto.Ed25519.PublicKey
