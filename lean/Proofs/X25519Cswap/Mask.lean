import Reference.X25519Cswap

namespace Crypto.X25519Cswap

def maskWord (swap : Bool) : BitVec 64 :=
  if swap then BitVec.allOnes 64 else 0#64

/-- RFC 7748 §5 expands a Boolean into a register mask by subtracting it from zero. -/
theorem rfc_mask (swap : Bool) : maskWord swap = 0#64 - (if swap then 1#64 else 0#64) := by
  cases swap <;> decide +kernel

theorem masked_left (swap : Bool) (left right : BitVec 64) :
    left ^^^ ((left ^^^ right) &&& maskWord swap) = (if swap then right else left) := by
  cases swap with
  | false => simp [maskWord]
  | true =>
    change left ^^^ ((left ^^^ right) &&& BitVec.allOnes 64) = right
    rw [BitVec.and_allOnes, ← BitVec.xor_assoc]
    simp

theorem masked_right (swap : Bool) (left right : BitVec 64) :
    right ^^^ ((left ^^^ right) &&& maskWord swap) = (if swap then left else right) := by
  rw [BitVec.xor_comm left right]
  exact masked_left swap right left

end Crypto.X25519Cswap
