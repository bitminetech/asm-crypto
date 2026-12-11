import Reference.X25519
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Ring
import Proofs.ChaCha20.KernelBV

namespace Crypto.X25519

open EthLib.Base.ByteOrder
open Crypto.X25519.Add (FieldElement modulus)

namespace Pinned

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem ofLE_last {k : Nat} (f : Fin (k + 1) → UInt8) :
    ofLE (Vector.ofFn f) =
      ofLE (Vector.ofFn fun i : Fin k => f i.castSucc) + 256 ^ k * (f (Fin.last k)).toNat := by
  induction k with
  | zero =>
    have empty (g : Fin 0 → UInt8) : ofLE (Vector.ofFn g) = 0 := by
      simp [ofLE_eq_foldr, Vector.toList_ofFn]
    rw [ofLE_ofFn_succ, empty, empty]
    simp [show Fin.last 0 = (0 : Fin 1) by rfl]
  | succ k ih =>
    rw [ofLE_ofFn_succ f, ih (fun i => f i.succ),
      ofLE_ofFn_succ (fun i : Fin (k + 1) => f i.castSucc)]
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero, Nat.pow_succ]
    ring

private theorem ofLE_digits (f : Fin 32 → UInt8) :
    ofLE (Vector.ofFn f) =
      (f 0).toNat + 256 * ofLE (Vector.ofFn fun i : Fin 30 => f i.castSucc.succ) +
        256 ^ 31 * (f (Fin.last 31)).toNat := by
  rw [ofLE_ofFn_succ, ofLE_last (fun i : Fin 31 => f i.succ)]
  simp only [Fin.succ_last, Nat.pow_succ]
  ring

private theorem reconstruct (x : FieldElement) :
    (Vector.ofFn fun i : Fin 32 => x[i]) = x := by
  ext i h
  simp

private theorem low8 (byte : UInt8) : (byte &&& 248).toNat = byte.toNat / 8 * 8 := by
  have exactMask : (byte &&& 248).toBitVec = (byte.toBitVec >>> (3 : Nat)) <<< (3 : Nat) := by
    simp only [UInt8.toBitVec_and]
    bv_kernel
  have limited := congrArg BitVec.toNat exactMask
  rw [UInt8.toNat_toBitVec, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt] at limited
  · exact limited
  · have h := byte.toNat_lt
    omega

private theorem high8 (byte : UInt8) : (byte &&& 127).toNat = byte.toNat % 128 := by
  simpa only [UInt8.toNat_and] using Nat.and_two_pow_sub_one_eq_mod byte.toNat 7

private theorem highScalar8 (byte : UInt8) :
    ((byte &&& 127) ||| 64).toNat = byte.toNat % 64 + 64 := by
  have exactMask : ((byte &&& 127) ||| 64).toBitVec = (byte.toBitVec &&& 63#8) + 64#8 := by
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or]
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ (by bv_kernel)]
    bv_kernel
  have limited := congrArg BitVec.toNat exactMask
  rw [UInt8.toNat_toBitVec, BitVec.toNat_add, BitVec.toNat_and,
    UInt8.toNat_toBitVec] at limited
  change _ = ((byte.toNat &&& 63) + 64) % 256 at limited
  have low : byte.toNat &&& 63 = byte.toNat % 64 :=
    Nat.and_two_pow_sub_one_eq_mod byte.toNat 6
  rw [low] at limited
  omega

private theorem scalar (key : FieldElement) :
    EthLib.Cryptography.X25519.decodeScalar key = decodeScalar key := by
  unfold EthLib.Cryptography.X25519.decodeScalar decodeScalar
  have raw := ofLE_digits (fun i : Fin 32 => key[i])
  rw [reconstruct] at raw
  rw [raw, ofLE_digits]
  simp only [Fin.val_zero, Fin.val_last, Fin.val_succ, Fin.val_castSucc]
  have middle (i : Fin 30) : i.val + 1 ≠ 0 ∧ i.val + 1 ≠ 31 := by omega
  simp only [middle, if_false, if_true,
    Nat.reduceEqDiff, Nat.reduceAdd, low8, highScalar8]
  let low := key[0].toNat
  let middleBytes := ofLE (Vector.ofFn fun i : Fin 30 => key[i.castSucc.succ])
  let high := key[Fin.last 31].toNat
  change low / 8 * 8 + 256 * middleBytes + 256 ^ 31 * (high % 64 + 64) =
    2 ^ 254 + 8 * (((low + 256 * middleBytes + 256 ^ 31 * high) / 8) % 2 ^ 251)
  have lo : low < 256 := key[0].toNat_lt
  have mid : middleBytes < 256 ^ 30 := ofLE_lt _
  omega

private theorem coordinate (key : FieldElement) :
    (EthLib.Cryptography.X25519.decodeUCoordinate key).val = decodeU key % modulus := by
  change ofLE (Vector.ofFn fun i : Fin 32 => if i.val = 31 then key[i] &&& 127 else key[i]) % modulus =
    (ofLE key % 2 ^ 255) % modulus
  apply congrArg (fun n => n % modulus)
  have raw := ofLE_digits (fun i : Fin 32 => key[i])
  rw [reconstruct] at raw
  rw [raw, ofLE_digits]
  simp only [Fin.val_zero, Fin.val_last, Fin.val_succ, Fin.val_castSucc]
  have middle (i : Fin 30) : i.val + 1 ≠ 31 := by omega
  simp only [middle, if_false, if_true, Nat.reduceEqDiff, high8]
  let low := key[0].toNat
  let middleBytes := ofLE (Vector.ofFn fun i : Fin 30 => key[i.castSucc.succ])
  let high := key[Fin.last 31].toNat
  change low + 256 * middleBytes + 256 ^ 31 * (high % 128) =
    (low + 256 * middleBytes + 256 ^ 31 * high) % 2 ^ 255
  have lo : low < 256 := key[0].toNat_lt
  have mid : middleBytes < 256 ^ 30 := ofLE_lt _
  omega


private abbrev UpstreamState := EthLib.Cryptography.X25519.LadderState
private abbrev UpstreamField := EthLib.Cryptography.X25519.Fp

private def project (s : UpstreamState) : LadderState :=
  ⟨s.x2.val, s.z2.val, s.x3.val, s.z3.val, s.swap⟩

private theorem project_swap (b : Bool) (s : UpstreamState) :
    project (EthLib.Cryptography.X25519.conditionalSwap b s) = (project s).swap b := by
  cases b <;> rfl

private theorem add_value (a b : UpstreamField) : (a + b).val = addMod a.val b.val := rfl
private theorem mul_value (a b : UpstreamField) : (a * b).val = mulMod a.val b.val := rfl

private theorem sub_value (a b : UpstreamField) : (a - b).val = subMod a.val b.val := by
  rw [Fin.val_sub]
  change (modulus - b.val + a.val) % modulus =
    (a.val % modulus + modulus - b.val % modulus) % modulus
  have af : a.val < modulus := a.isLt
  have bf : b.val < modulus := b.isLt
  rw [Nat.mod_eq_of_lt af, Nat.mod_eq_of_lt bf]
  exact congrArg (fun n => n % modulus) (by omega)

private theorem a24_value : (121665 : UpstreamField).val = 121665 := by decide +kernel

private theorem project_step (u : UpstreamField) (bit : Bool) (s : UpstreamState) :
    project (EthLib.Cryptography.X25519.ladderStep u bit s) = ladderStep u.val bit (project s) := by
  have flag : (project s).previousBit = s.swap := rfl
  simp only [EthLib.Cryptography.X25519.ladderStep, ladderStep, flag, ← project_swap]
  simp only [project, add_value, sub_value, mul_value, a24_value, squareMod]

private theorem project_fold_zero (scalar : Nat) (u : UpstreamField) (s : UpstreamState) :
    project ((List.range 0).foldl (fun state i =>
      EthLib.Cryptography.X25519.ladderStep u (scalar.testBit (0 - 1 - i)) state) s) =
        ladderRemaining scalar u.val 0 (project s) := by rfl

private theorem remaining_succ (scalar u n : Nat) (s : LadderState) :
    ladderRemaining scalar u (n + 1) s =
      ladderRemaining scalar u n (ladderStep u (scalar.testBit n) s) := by
  exact ladderIter.eq_2 _ _ _

private theorem fold_succ {α : Type} (f : Nat → α → α) (n : Nat) (s : α) :
    ((List.range (n + 1)).foldl (fun state i => f (n + 1 - 1 - i) state) s) =
    ((List.range n).foldl (fun state i => f (n - 1 - i) state) (f n s)) := by
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.succ_sub_one, Nat.sub_zero]
  have steps : (fun (state : α) i => f (n - i.succ) state) =
      (fun (state : α) i => f (n - 1 - i) state) := by
    funext state i
    rw [show n - i.succ = n - 1 - i by omega]
  exact congrArg (fun step => List.foldl step (f n s) (List.range n)) steps

private theorem project_fold (scalar : Nat) (u : UpstreamField) (n : Nat) (s : UpstreamState) :
    project ((List.range n).foldl (fun state i =>
      EthLib.Cryptography.X25519.ladderStep u (scalar.testBit (n - 1 - i)) state) s) =
        ladderRemaining scalar u.val n (project s) := by
  induction n generalizing s with
  | zero => exact project_fold_zero scalar u s
  | succ n ih =>
    let advance (i : Nat) := EthLib.Cryptography.X25519.ladderStep u (scalar.testBit i)
    exact (congrArg project (fold_succ advance n s)).trans
      ((ih (advance n s)).trans
        ((congrArg (ladderRemaining scalar u.val n) (project_step u (scalar.testBit n) s)).trans
          (remaining_succ scalar u.val n (project s)).symm))

theorem sharedCoordinate_bytes (k u : FieldElement) :
    EthLib.Cryptography.X25519.x25519 k u = toLE 32 (sharedCoordinate k u) := by
  let q := EthLib.Cryptography.X25519.decodeUCoordinate u
  let init : UpstreamState := ⟨1, 0, q, 1, false⟩
  let s := EthLib.Cryptography.X25519.ladder (EthLib.Cryptography.X25519.decodeScalar k) q
  have ladderProjection : project s =
      ladderRemaining (decodeScalar k) (decodeU u % modulus) 255 (LadderState.initial (decodeU u % modulus)) := by
    change project ((List.range 255).foldl _ init) = _
    rw [scalar]
    rw [show 254 = 255 - 1 by rfl]
    rw [project_fold]
    have val : q.val = decodeU u % modulus := coordinate u
    have starts : project init = LadderState.initial q.val := by rfl
    rw [starts, val]
  let t := EthLib.Cryptography.X25519.conditionalSwap s.swap s
  have result : project t = ladder (decodeScalar k) (decodeU u) := by
    rw [show project t = (project s).swap s.swap from project_swap _ _,
      ← show (project s).previousBit = s.swap by rfl, ladderProjection]
    rfl
  have invInput : Crypto.X25519.Mul.Standard.fieldValue (toLE 32 t.z2.val) = t.z2 := by
    apply Fin.ext
    change ofLE (toLE 32 t.z2.val) % modulus = _
    have val := t.z2.isLt
    change t.z2.val < modulus at val
    rw [ofLE_toLE, Nat.mod_eq_of_lt (Nat.lt_trans val (by decide : modulus < 256 ^ 32)), Nat.mod_eq_of_lt val]
  have upstreamAffine := Invert.ladder_affine t (toLE 32 t.z2.val) invInput
  change _ = toLE 32 (affine (ladder (decodeScalar k) (decodeU u)))
  rw [← result, affine_correct]
  change EthLib.Cryptography.X25519.encodeUCoordinate (Fin.ofNat EthLib.Cryptography.X25519.modulus
    (t.x2.val * Nat.powMod t.z2.val Invert.exponent EthLib.Cryptography.X25519.modulus)) = _
  rw [← upstreamAffine]
  unfold EthLib.Cryptography.X25519.encodeUCoordinate
  rw [mul_value, Invert.reference_val]
  have val := t.z2.isLt
  change t.z2.val < modulus at val
  simp only [Invert.inverseReference, ofLE_toLE, project, mulMod]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans val (by decide : modulus < 256 ^ 32)), Nat.mul_mod_mod]

/-- The wrapper rejects the all-zero result and otherwise returns the exact
bytes produced by the pinned X25519 specification. -/
def ethLibReference (scalar u : FieldElement) : Option FieldElement :=
  let value := EthLib.Cryptography.X25519.x25519 scalar u
  if ofLE value = 0 then none else some value

theorem reference_eq_ethLib (scalar u : FieldElement) :
    reference scalar u = ethLibReference scalar u := by
  have fit : sharedCoordinate scalar u < 256 ^ 32 := by
    apply Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < modulus))
    decide
  simp only [reference, ethLibReference, sharedCoordinate_bytes, ofLE_toLE, Nat.mod_eq_of_lt fit]

end Pinned
end Crypto.X25519
