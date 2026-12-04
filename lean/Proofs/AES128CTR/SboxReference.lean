import Reference.AES128Sbox
import Proofs.AES128CTR.Sbox

namespace Crypto.AES128CTR

/-- Decode the little-endian bit planes into the bytes they represent. -/
def sboxLanes (planes : Planes 64) (lane : Fin 64) : UInt8 :=
  laneByte (atLane planes lane.val)

theorem sboxLanes_injective : Function.Injective sboxLanes := by
  intro x y same
  funext plane
  apply BitVec.eq_of_getLsbD_eq
  intro lane inside
  have byte := congrFun same (⟨lane, inside⟩ : Fin 64)
  have bit := congrArg (fun value : UInt8 => value.toBitVec.getLsbD plane.val) byte
  simpa only [sboxLanes, laneByte_bit _ plane.val plane.isLt, Fin.eta,
    atLane, laneBit, BitVec.getLsbD_ofBool, Bool.true_and] using bit

theorem sbox_lanes_substitute (planes : Planes 64) :
    sboxLanes (substitute planes) = Crypto.Reference.aes128Sbox (sboxLanes planes) := by
  funext lane
  exact substitute_lane planes lane.isLt

end Crypto.AES128CTR
