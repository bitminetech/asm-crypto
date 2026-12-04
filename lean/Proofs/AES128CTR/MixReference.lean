import Proofs.AES128CTR.Mix
import Reference.AES128Mix

namespace Crypto.AES128CTR

theorem mix_round_reference (data key : Planes 64) (columns : Bool) (block : Fin 4) :
    blockInPlanes (mixRound data key columns) block =
      Crypto.Reference.aes128Mix (blockInPlanes data block) (blockInPlanes key block) columns :=
  blockInPlanes_mixRound data key block columns

/-- Each bit of the native 64-byte representation is covered by the four reference blocks. -/
theorem mix_blocks_determine_planes {left right : Planes 64}
    (blocks : ∀ block, blockInPlanes left block = blockInPlanes right block) :
    left = right := by
  funext plane
  apply BitVec.eq_of_getLsbD_eq
  intro lane within
  let block : Fin 4 := ⟨lane / 16, by omega⟩
  let byte : Fin 16 := ⟨lane % 16, Nat.mod_lt _ (by decide)⟩
  have index : 16 * block.val + byte.val = lane := by
    dsimp [block, byte]
    omega
  have value := congrArg (fun b : EthLib.Cryptography.Aes.Block => b[byte.val]) (blocks block)
  simp only [blockInPlanes, Vector.getElem_ofFn, index] at value
  have bit := congrArg (fun b : UInt8 => b.toBitVec.getLsbD plane.val) value
  simpa only [laneByte_bit _ _ plane.isLt, atLane, laneBit, Fin.eta, BitVec.getLsbD_ofBool,
    decide_true, Bool.true_and] using bit

end Crypto.AES128CTR
