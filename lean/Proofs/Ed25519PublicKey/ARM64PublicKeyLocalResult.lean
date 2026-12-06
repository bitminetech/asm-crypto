import Proofs.Ed25519PublicKey.ARM64PublicKeyReference

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (reference)

theorem publicKey_localResult {windows base s seed} (path : PublicKeyPlacement windows base s)
    (data : PublicKeyReferencePlacement windows base s seed) :
    PublicKeyExecution windows base s ∧
      fieldAt (publicKeyReturned windows base s) (s.readReg64 .x1) = reference seed ∧
      PublicKeyABI s (publicKeyReturned windows base s) :=
  ⟨publicKey_replays windows base s path, publicKeyReturned_reference path data⟩

end Crypto.Ed25519.PublicKey.ARM64
