import Reference.P256PublicKey
import Reference.P256PublicKeyEthLib

namespace Crypto.P256.PublicKey

/-- The private-scalar bound is the scalar-field modulus pinned by EthLib. -/
theorem order_eq_ethlib : order = EthLib.Cryptography.Secp256r1.Fn.modulus := rfl

/-- The wrapper accepts exactly the nonzero canonical EthLib scalar values. -/
theorem valid_iff_ethlib (scalar : Nat) :
    valid scalar = true ↔ 0 < scalar ∧ scalar < EthLib.Cryptography.Secp256r1.Fn.modulus := by
  simp [valid, order_eq_ethlib]

/-- Invalid scalar rejection agrees with the upstream-backed adapter. -/
theorem ethlibDerive_eq_none_iff (scalar : Nat) :
    ethlibDerive scalar = none ↔ valid scalar = false := by
  unfold ethlibDerive valid
  rw [order_eq_ethlib]
  split <;> simp_all

end Crypto.P256.PublicKey
