import Reference.Ed25519ExpandRFC
import Proofs.Ed25519PublicKey.PruningBytes
import Proofs.SHA512Blocks.SeedDigestAgreement
import Proofs.SHA512OneShot.EthLibDigest

namespace Crypto.Ed25519.Expand

open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.Ed25519.PublicKey (prunedBytes prunedBytes_reference)
open Crypto.Reference.Ed25519ExpandRFC (reference)
open EthLib.Cryptography.Hash

theorem sha512_seed (seed : Vector UInt8 32) :
    Sha512.hash64 ⟨seed.toArray⟩ = hashSeed seed :=
  (Crypto.Reference.SHA512Digest.upstream_hash seed.toArray).trans
    (Crypto.SHA512Blocks.seedDigestAgreement seed)

theorem rfc_agrees (seed : Vector UInt8 32) :
    reference seed = (prunedBytes (hashSeed seed),
      Vector.ofFn fun i : Fin 32 => (hashSeed seed)[32 + i.val]!) := by
  unfold reference
  rw [sha512_seed, prunedBytes_reference]
  rfl

end Crypto.Ed25519.Expand
