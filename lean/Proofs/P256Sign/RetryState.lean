import Proofs.P256Sign.MacSeed

namespace Crypto.P256.Sign
open EthLib.Cryptography.Rfc6979 (NonceState nonceReject)

attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac

theorem advance_empty (st : NonceState) :
    advance st.key st.value ByteArray.empty 0 = nonceReject st := by
  simp [advance,reseed,Mac.tag,nonceReject]

end Crypto.P256.Sign
