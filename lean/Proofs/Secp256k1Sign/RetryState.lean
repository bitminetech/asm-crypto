import Proofs.Secp256k1Sign.MacSeed

namespace Crypto.Secp256k1.Sign
open EthLib.Cryptography.Rfc6979 (NonceState nonceReject)

attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac

theorem advance_empty (st : NonceState) :
    advance st.key st.value ByteArray.empty 0 = nonceReject st := by
  simp [advance,reseed,Mac.tag,nonceReject]

end Crypto.Secp256k1.Sign
