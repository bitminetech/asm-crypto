import Proofs.BlsG2Add.X86CopyFill
import Proofs.BlsG2Add.Output

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.BlsG2Double (pointRegion pointValue)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute fromReg relative)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

theorem write_words_join (m : Arm64.Memory) (p : Val) (a b : Nat) (first second : Nat → Val) :
    writeWords (writeWords m p first a) (p+BitVec.ofNat 64 (8 * a)) second b =
      writeWords m p (fun n => if n < a then first n else second (n-a)) (a+b) := by
  have head (n : Nat) (fits : n ≤ a) :
      writeWords m p first n = writeWords m p (fun n => if n < a then first n else second (n-a)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold writeWords
      rw [ih (by omega),if_pos (by omega)]
  induction b with
  | zero => exact head _ (by omega)
  | succ b ih =>
    change (writeWords (writeWords m p first a) (p+BitVec.ofNat 64 (8 * a)) second b).write64
      (p+BitVec.ofNat 64 (8 * a)+BitVec.ofNat 64 (8 * b)) (second b) =
      (writeWords m p (fun n => if n < a then first n else second (n-a)) (a+b)).write64
        (p+BitVec.ofNat 64 (8 * (a+b))) (if a+b < a then first (a+b) else second (a+b-a))
    rw [ih,if_neg (by omega),show a+b-a = b by omega,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem write_words_replace (m : Arm64.Memory) (p : Val) (n : Nat) (f g : Nat → Val)
    (same : ∀ i < n, f i = g i) : writeWords m p f n = writeWords m p g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold writeWords
    rw [ih (fun i h => same i (by omega)),same n (by omega)]

def infinityWords (m : Arm64.Memory) (p : Val) (i : Nat) : Val :=
  if i < 6 then wordAt m p i else if 12 ≤ i ∧ i < 18 then wordAt m p (i-12) else 0#64

theorem filled_point (m pool : Arm64.Memory) (dst one : Val)
    (value : (readWords pool one).value = 2^384%modulus) :
    pointValue (writeWords m dst (infinityWords pool one) 36) dst = infinity := by
  let out := writeWords m dst (infinityWords pool one) 36
  have word (i j : Fin 6) :
      out.read64 (dst+BitVec.ofNat 64 (48 * i.val)+BitVec.ofNat 64 (8 * j.val)) =
        if i.val = 0 ∨ i.val = 2 then wordAt pool one j.val else 0#64 := by
    have k : 6 * i.val+j.val < 36 := by have := i.isLt; have := j.isLt; omega
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 48 * i.val+8 * j.val = 8 * (6 * i.val+j.val) by omega]
    rw [writeWords_word m dst (infinityWords pool one) 36 _ k (by decide)]
    unfold infinityWords
    have small := j.isLt
    by_cases x : i.val = 0
    · simp [x,small]
    · by_cases y : i.val = 2
      · rw [if_neg (by omega),if_pos (by omega),if_pos (.inr y)]
        congr 1
        omega
      · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have readLane (j : Fin 6) :
      nthWord (readWords pool one) j.val = wordAt pool one j.val := by
    fin_cases j <;> simp [nthWord,readWords,wordAt]
  have zeroLane (j : Fin 6) : nthWord (⟨0,0,0,0,0,0⟩ : Words) j.val = 0#64 := by
    fin_cases j <;> rfl
  have field (i : Fin 6) :
      readWords out (dst+BitVec.ofNat 64 (48 * i.val)) =
        if i.val = 0 ∨ i.val = 2 then readWords pool one else ⟨0,0,0,0,0,0⟩ := by
    by_cases h : i.val = 0 ∨ i.val = 2
    · rw [if_pos h]
      apply words_from_read
      intro j
      rw [word i j,if_pos h,readLane]
    · rw [if_neg h]
      apply words_from_read
      intro j
      rw [word i j,if_neg h,zeroLane]
  have h0 : readWords out dst = readWords pool one := by
    have h := field 0
    change readWords out (dst+0#64) = readWords pool one at h
    simpa only [BitVec.add_zero] using h
  have h1 : readWords out (dst+48#64) = ⟨0,0,0,0,0,0⟩ := field 1
  have h2 : readWords out (dst+96#64) = readWords pool one := field 2
  have h3 : readWords out (dst+144#64) = ⟨0,0,0,0,0,0⟩ := field 3
  have h4 : readWords out (dst+192#64) = ⟨0,0,0,0,0,0⟩ := field 4
  have h5 : readWords out (dst+240#64) = ⟨0,0,0,0,0,0⟩ := field 5
  change pointValue out dst = _
  unfold pointValue readFp2 Crypto.BlsFp2Add.Coefficients.values infinity
  rw [show dst+96#64+48#64 = dst+144#64 by bv_omega,show dst+192#64+48#64 = dst+240#64 by bv_omega]
  rw [h0,h1,h2,h3,h4,h5,value]
  rfl

end Crypto.BlsG2Add.X86_64
