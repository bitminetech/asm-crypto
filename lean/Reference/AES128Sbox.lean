import EthLib.Cryptography.Aes.Block

namespace Crypto.Reference

/-- FIPS 197 SubBytes, applied independently to all 64 bytes represented by a
    four-block bit-sliced state. -/
def aes128Sbox (input : Fin 64 → UInt8) (lane : Fin 64) : UInt8 :=
  EthLib.Cryptography.Aes.sbox (input lane)

end Crypto.Reference
