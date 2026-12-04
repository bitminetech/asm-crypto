import Reference.AES128CTR

namespace Crypto.Reference

open EthLib.Cryptography.Aes (Block addRoundKey mixColumns shiftRows)

/-- The FIPS 197 transformation after SubBytes, with MixColumns omitted in the final round. -/
def aes128Mix (data key : Block) (columns : Bool) : Block :=
  let shifted := shiftRows data
  addRoundKey (if columns then mixColumns shifted else shifted) key

end Crypto.Reference
