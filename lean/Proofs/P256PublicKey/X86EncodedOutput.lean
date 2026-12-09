import Proofs.P256PublicKey.X86SerializeTagOutput

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- The complete serializer output encodes the returned affine point. -/
theorem encoded_output {base : Val} {a : Authority} {s t out : Cpu} {q : PointMul.Point}
    (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (mul : PointMul.X86_64.Result (mulEntered s) t q)
    (inv : PointAffine.X86_64.Invocation (affineBase base) a (affineEntered t))
    (affine : PointAffine.X86_64.Result (affineEntered t) out inv.inputPoint) (i : Fin 65) :
    (serialized out).mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) =
      ((encode (PointAffine.reference ⟨q.x, q.y, q.z⟩)).get i).toBitVec := by
  obtain ⟨_, stack, live, ptr, x, y⟩ := affine_ready c place yes mul inv affine
  have length := i.isLt
  by_cases first : i.val = 0
  · change (serialized out).mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) =
      (encode (PointAffine.reference ⟨q.x, q.y, q.z⟩))[i.val].toBitVec
    unfold encode
    rw [Vector.getElem_append_left (by omega : i.val < 33), Vector.getElem_append_left (by omega : i.val < 1)]
    simp only [first]
    change (serialized out).mem.read (s.regs.get .rsi + 0#64) = 4#8
    rw [BitVec.add_zero]
    exact serialized_tag c live ptr
  · by_cases isX : i.val < 33
    · let j : Fin 32 := ⟨i.val - 1, by omega⟩
      have jEq : 1 + j.val = i.val := by dsimp [j]; omega
      have byte := (serialized_coordinate_bytes c live ptr stack j).1
      rw [x] at byte
      have addr : s.regs.get .rsi + 1#64 + BitVec.ofNat 64 j.val =
          s.regs.get .rsi + BitVec.ofNat 64 i.val := by rw [BitVec.add_assoc, ← jEq, BitVec.ofNat_add]
      rw [addr] at byte
      change (serialized out).mem.read _ = (encode (PointAffine.reference ⟨q.x, q.y, q.z⟩))[i.val].toBitVec
      unfold encode
      rw [Vector.getElem_append_left isX, Vector.getElem_append_right isX (by omega : 1 ≤ i.val)]
      exact byte
    · let j : Fin 32 := ⟨i.val - 33, by omega⟩
      have jEq : 33 + j.val = i.val := by dsimp [j]; omega
      have byte := (serialized_coordinate_bytes c live ptr stack j).2
      rw [y] at byte
      have addr : s.regs.get .rsi + 33#64 + BitVec.ofNat 64 j.val =
          s.regs.get .rsi + BitVec.ofNat 64 i.val := by rw [BitVec.add_assoc, ← jEq, BitVec.ofNat_add]
      rw [addr] at byte
      change (serialized out).mem.read _ = (encode (PointAffine.reference ⟨q.x, q.y, q.z⟩))[i.val].toBitVec
      unfold encode
      rw [Vector.getElem_append_right length (by omega : 33 ≤ i.val)]
      exact byte

end Crypto.P256.PublicKey.X86_64
