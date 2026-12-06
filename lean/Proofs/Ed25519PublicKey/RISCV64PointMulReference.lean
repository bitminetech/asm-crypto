import Proofs.Ed25519PublicKey.RISCV64PointMulResult
import Proofs.Ed25519PublicKey.RISCV64ScalarBits

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Ed25519.PublicKey (ExtendedPoint neutral scalarMul prefixPoint prefixPoint_next prefixPoint_complete
  selectionBit)

structure PointMulReferenceInput (s : CPU) (base : ExtendedPoint) (scalar : Nat) where
  initial : (pointAt s (s.reg 2#5)).point = neutral
  round : ∀ i < 256, PointMulIterationGeometry (mulLoop s i)
  baseWords : ∀ i < 256,
    (pointAt (mulDoubled (mulLoop s i)) ((mulLoop s i).reg 2#5 + 256#64)).point = base
  index : ∀ i < 256, (mulAdded (mulLoop s i)).reg 18#5 = BitVec.ofNat 64 (255 - i)
  byte : ∀ i < 256,
    let prep := mulAdded (mulLoop s i)
    prep.mem.read8 (prep.reg 9#5 + BitVec.ofNat 64 ((255 - i) / 8)) = scalarByte scalar ((255 - i) / 8)

private theorem prefix_next (prior base : ExtendedPoint) (scalar i : Nat) (bound : i < 256)
    (ready : prior = prefixPoint base scalar 256 i) :
    (if decide (selectionBit scalar 256 i = 1) then Crypto.Ed25519.PublicKey.add
      (Crypto.Ed25519.PublicKey.double prior) base else Crypto.Ed25519.PublicKey.double prior) =
      prefixPoint base scalar 256 (i + 1) := by
  rw [ready, prefixPoint_next base scalar 256 i bound]
  unfold selectionBit
  by_cases chosen : scalar / 2 ^ (256 - (i + 1)) % 2 = 1 <;> simp [chosen]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem mulLoop_reference (s : CPU) (base : ExtendedPoint) (scalar : Nat)
    (ready : PointMulReferenceInput s base scalar) (n : Nat) (bound : n ≤ 256) :
    (pointAt (mulLoop s n) ((mulLoop s n).reg 2#5)).point = prefixPoint base scalar 256 n := by
  induction n with
  | zero => exact ready.initial
  | succ n ih =>
    let mid := mulLoop s n
    let added := mulAdded mid
    have step := mulIteration_reference mid (ready.round n (by omega))
    have bit := scalarBit_round added scalar n (by omega) (ready.index n (by omega)) (ready.byte n (by omega))
    have result := step.point
    rw [bit, ready.baseWords n (by omega)] at result
    change (pointAt (mulIteration mid) ((mulIteration mid).reg 2#5)).point = _
    rw [step.stack]
    exact result.trans (prefix_next _ base scalar n (by omega) (ih (by omega)))

theorem mulLoop_result (s : CPU) (base : ExtendedPoint) (scalar : Nat)
    (ready : PointMulReferenceInput s base scalar) :
    (pointAt (mulLoop s 256) ((mulLoop s 256).reg 2#5)).point = scalarMul base 256 scalar :=
  (mulLoop_reference s base scalar ready 256 (by decide)).trans (prefixPoint_complete base scalar 256)

end Crypto.Ed25519.PublicKey.RISCV64
