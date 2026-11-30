import EthLib.Cryptography.ChaCha20Poly1305

namespace Crypto.Reference

open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce ChaCha20Poly1305Error)

abbrev chacha20Block : Key → UInt32 → Nonce → Vector UInt8 64 :=
  EthLib.Cryptography.ChaCha20Poly1305.block

abbrev chacha20Xor : Key → UInt32 → Nonce → ByteArray → Except ChaCha20Poly1305Error ByteArray :=
  EthLib.Cryptography.ChaCha20Poly1305.crypt

end Crypto.Reference
