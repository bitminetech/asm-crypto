import Proofs.Ed25519PublicKey.ARM64RootABI
import Proofs.Ed25519PublicKey.ARM64PublicKeyExecution

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)

attribute [local irreducible] publicKeyEncoded

theorem publicKeyReturned_abi (windows : Bool) (base : Word) (s : Arm64.State)
    (live : (publicKeyEncoded windows base s).status = s.status)
    (frame : PublicKeySavedFrame s (publicKeyReadyReturn windows base s)) :
    PublicKeyABI s (publicKeyReturned windows base s) ∧
      (publicKeyReturned windows base s).mem = (publicKeyEncoded windows base s).mem :=
  epilogueABI s (publicKeyEncoded windows base s) live frame

end Crypto.Ed25519.PublicKey.ARM64
