import Proofs.Secp256k1PublicKey.Parity
import Proofs.Secp256k1ECDH.X86SerializeTagOutput

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode sec1_tag)

open X86
open Crypto.Baseline (Authority)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- The complete serializer output encodes the returned affine point. -/
theorem encoded_output {base : Val} {a : Authority} {s t out : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (mul : PointMul.X86_64.Result (mulEntered s) t q)
    (inv : PointAffine.X86_64.Invocation (affineBase base) a (affineEntered t))
    (affine : PointAffine.X86_64.Result (affineEntered t) out inv.inputPoint) (i : Fin 33) :
    (serialized out).mem.read (s.regs.get .rdx + BitVec.ofNat 64 i.val) =
      ((encode (PointAffine.reference ⟨q.x, q.y, q.z⟩)).get i).toBitVec := by
  obtain ⟨_, stack, live, ptr, x, y⟩ := affine_ready c place yes mul inv affine
  have length := i.isLt
  by_cases first : i.val = 0
  · change (serialized out).mem.read (s.regs.get .rdx + BitVec.ofNat 64 i.val) =
      (encode (PointAffine.reference ⟨q.x, q.y, q.z⟩))[i.val].toBitVec
    unfold encode
    rw [Vector.getElem_append_left (by omega : i.val < 1)]
    simp only [first]
    change (serialized out).mem.read (s.regs.get .rdx + 0#64) =
      (UInt8.ofNat (2 + (PointAffine.reference ⟨q.x, q.y, q.z⟩).2 % 2)).toBitVec
    rw [BitVec.add_zero]
    exact (serialized_tag c live ptr).trans
      (sec1_tag (Crypto.P256.ModMul.X86_64.readLimbs out.mem (out.regs.get .rsp + 256#64)) _ y)
  · have isX : i.val < 33 := i.isLt
    let j : Fin 32 := ⟨i.val - 1, by omega⟩
    have jEq : 1 + j.val = i.val := by dsimp [j]; omega
    have byte := serialized_coordinate_bytes c live ptr stack j
    rw [x] at byte
    have addr : s.regs.get .rdx + 1#64 + BitVec.ofNat 64 j.val =
        s.regs.get .rdx + BitVec.ofNat 64 i.val := by rw [BitVec.add_assoc, ← jEq, BitVec.ofNat_add]
    rw [addr] at byte
    change (serialized out).mem.read _ = (encode (PointAffine.reference ⟨q.x, q.y, q.z⟩))[i.val].toBitVec
    unfold encode
    rw [Vector.getElem_append_right isX (by omega : 1 ≤ i.val)]
    exact byte

end Crypto.Secp256k1.ECDH.X86_64
