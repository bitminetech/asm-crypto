import Reference.KzgDomain
import Reference.KzgBitReversal
import Proofs.KzgRootsOfUnity.Reference

set_option autoImplicit false

namespace Crypto.Kzg.Domain

open EthLib.Cryptography.Kzg (computeRootsOfUnity rootsOfUnityBrp)
open EthLib.Cryptography.Kzg.BitReversal (reverseBits bitReversalPermutation)
open Crypto.KzgBitReversal (Index reversed)

theorem reference_size : reference.size = 4096 := by
  simp [reference]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem reversal_index : ∀ i : Index 12, reverseBits i.val 4096 = (reversed 12 i).val := by
  decide +kernel

set_option maxHeartbeats 2500000 in
private theorem apply_permutation {A B : Type} (data : Array A) (shape : data.size = 4096)
    (encode : A → B) (i : Index 12) :
    ((bitReversalPermutation data).map encode)[i.val]'(by simp [bitReversalPermutation, shape]) =
      (data.map encode)[(reversed 12 i).val]'(by simpa only [Array.size_map, shape] using (reversed 12 i).isLt) := by
  simp only [bitReversalPermutation, Array.getElem_map, Array.getElem_ofFn, shape]
  simp only [reversal_index i]

set_option maxHeartbeats 2000000 in
theorem reference_at (i : Index 12) :
    reference[i.val]'(by rw [reference_size]; exact i.isLt) =
      (Crypto.Kzg.RootsOfUnity.reference 4096)[(reversed 12 i).val]'(by
        rw [Crypto.Kzg.RootsOfUnity.size_reference]
        exact (reversed 12 i).isLt) :=
  apply_permutation _ (EthLib.Cryptography.Kzg.size_computeRootsOfUnity 4096) Crypto.Kzg.FrInverse.encode i

end Crypto.Kzg.Domain
