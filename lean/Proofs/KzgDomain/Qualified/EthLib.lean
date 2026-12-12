import Proofs.KzgDomain.Reference

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified

open Crypto.Kzg.FrInverse (decode encode)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open EthLib.Cryptography.Kzg (rootsOfUnityBrp)
open Crypto.KzgBitReversal (Index)

theorem upstream_size : (rootsOfUnityBrp 4096).size = 4096 := by
  simp [rootsOfUnityBrp, EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation]

theorem encoded_at (i : Index 12) :
    reference[i.val]'(by rw [reference_size]; exact i.isLt) =
      encode ((rootsOfUnityBrp 4096)[i.val]'(by rw [upstream_size]; exact i.isLt)) := by
  simp only [reference, Array.getElem_map]

theorem canonical_and_decoded (i : Index 12) :
    let word := reference[i.val]'(by rw [reference_size]; exact i.isLt)
    ofLE word < modulus ∧
      decode word = (rootsOfUnityBrp 4096)[i.val]'(by rw [upstream_size]; exact i.isLt) := by
  simp only [encoded_at, Crypto.Kzg.RootsOfUnity.decode_encode, and_true]
  unfold encode
  rw [ofLE_toLE, Nat.mod_eq_of_lt]
  · exact Crypto.Kzg.FrInverse.encoded_canonical _
  · exact (Crypto.Kzg.FrInverse.encoded_canonical _).trans (by decide +kernel)

end Crypto.Kzg.Domain.Qualified
