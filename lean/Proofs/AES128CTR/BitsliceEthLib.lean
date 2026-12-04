import Proofs.AES128CTR.BitsliceReference
import Proofs.AES128CTR.Cipher

namespace Crypto.AES128CTR

/-- The layout conversion preserves every EthLib AES block in the four-block state. -/
theorem bitslice_preserves_blocks (input : Words) (block : Fin 4) :
    blockInPlanes (Crypto.Reference.aes128Bitslice false input) block = blockInWords input block := by
  rw [← bitslice_reference input false]
  exact blockInPlanes_bitslice input block

theorem unbitslice_preserves_blocks (input : Words) (block : Fin 4) :
    blockInWords (Crypto.Reference.aes128Bitslice true input) block = blockInPlanes input block := by
  rw [← bitslice_reference input true]
  change blockInWords (unbitslice input) block = blockInPlanes input block
  rw [← blockInPlanes_bitslice (unbitslice input) block, bitslice_unbitslice]

end Crypto.AES128CTR
