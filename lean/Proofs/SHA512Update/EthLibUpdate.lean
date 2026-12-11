import Reference.SHA512Update
import Proofs.SHA512Blocks.EthLibCompression

namespace Crypto.Reference.SHA512Update

open Crypto.Reference.SHA512Block (State)
open Crypto.Reference.SHA512Blocks (fromEthLib toEthLib chain_agrees)
open Crypto.Reference.SHA512Final (Input)

def ethLibChain (input : Input) (message : Array UInt8) : State :=
  let bytes : ByteArray := ⟨pending input message⟩
  fromEthLib (EthLib.Cryptography.Hash.Sha512.chain bytes (bytes.size / 128) 0
    (by change 0 + 128 * (bytes.size / 128) ≤ bytes.size; omega) (toEthLib input.chain))

theorem seeded_chain_agrees (input : Input) (message : Array UInt8) :
    ethLibChain input message = chain input message := by
  let bytes : ByteArray := ⟨pending input message⟩
  have whole : 128 * 0 + 128 * (bytes.size / 128) ≤ bytes.size := by
    have h := Nat.mod_add_div bytes.size 128
    omega
  have h := chain_agrees bytes (bytes.size / 128) 0 whole input.chain
  simp only [Nat.mul_zero, ← List.range_eq_range'] at h
  unfold ethLibChain chain
  change fromEthLib (EthLib.Cryptography.Hash.Sha512.chain bytes (bytes.size / 128) 0 _ _) = _
  rw [h, Crypto.Reference.SHA512Blocks.fromEthLib_toEthLib]
  rfl

end Crypto.Reference.SHA512Update
