namespace Crypto.Ed25519.ScalarMul

/-- The multiplication kernel reads the first 40 bytes of a borrowed
    modulus record. The full record extent is fixed by its calling ABI. -/
class ModulusLayout where
  bytes : Nat
  hasInverse : 40 ≤ bytes

def secp256k1Layout : ModulusLayout := ⟨104, by decide⟩

instance ed25519Layout : ModulusLayout := ⟨136, by decide⟩

end Crypto.Ed25519.ScalarMul
