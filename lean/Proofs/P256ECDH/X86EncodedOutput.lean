import Proofs.P256ECDH.X86SuccessReturn

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- The complete serializer output encodes the returned affine point. -/
theorem encoded_output {base : Val} {a : Authority} {s t out : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (mul : PointMul.X86_64.Result (mulEntered s) t q)
    (inv : PointAffine.X86_64.Invocation (affineBase base) a (affineEntered t))
    (affine : PointAffine.X86_64.Result (affineEntered t) out inv.inputPoint) (i : Fin 32) :
    (serialized out).mem.read (s.regs.get .rdx + BitVec.ofNat 64 i.val) =
      ((EthLib.Base.ByteOrder.toBE 32 (PointAffine.reference ⟨q.x, q.y, q.z⟩).1).get i).toBitVec := by
  obtain ⟨_, stack, live, ptr, x, y⟩ := affine_ready c place yes mul inv affine
  have load : CoordinateLoaded 224 out (loadedX out) := coordinate_loaded out 224 live
  have store : CoordinateEmitted 0 (loadedX out) (emittedX out) := coordinate_emitted _ _ (load.live.trans live)
  have bytes := coordinate_memory_byte (loadedX out) 0 i
  have value := congrArg Crypto.P256.ModAdd.Words.value load.words
  rw [load.output,ptr,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,value] at bytes
  have serial := serialized_state out live
  rw [serial.2.2.2.1,store.memory]
  rw [show BitVec.ofNat 64 224 = 224#64 from rfl,x] at bytes
  exact bytes

end Crypto.P256.ECDH.X86_64
