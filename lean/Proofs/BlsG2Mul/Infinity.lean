import Proofs.BlsG2Add.X86FillWrite
import Proofs.BlsG2Mul.Memory

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Mul
open Crypto.Baseline (Region)
open Crypto.BlsG2Add (wordAt infinity_coordinates)
open Crypto.BlsG2Add.X86_64 (infinityWords write_words_join write_words_replace filled_point)
open Crypto.BlsG2Double (pointValue pointRegion)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.Poly1305 (Word)
open Arm64 (Memory)
open EthLib.Cryptography.Bls (G1)

def initialized (m : Memory) (dst one : Word) :=
  writeWords m dst (infinityWords m one) 36

theorem initialized_value {m : Memory} {dst one : Word}
    (value : (readWords m one).value = 2^384%modulus) :
    Holds (initialized m dst one) dst G1.zero := by
  letI : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨false⟩
  unfold Holds initialized
  rw [infinity_coordinates]
  exact filled_point _ _ _ _ value

theorem init_memory {m b d e out : Memory} {dst one : Word}
    (valid : (pointRegion dst).Valid) (pool : (⟨one,48⟩ : Region).Valid)
    (apart : (pointRegion dst).Disjoint ⟨one,48⟩)
    (x : b = writeWords m dst (wordAt m one) 6)
    (imag : d = writeWords b (dst+48#64) (fun _ => 0) 6)
    (y : e = writeWords d (dst+96#64) (wordAt d one) 6)
    (rest : out = writeWords e (dst+144#64) (fun _ => 0) 18) :
    out = initialized m dst one := by
  letI : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨false⟩
  have initial : d = writeWords m dst (fun i => if i < 6 then wordAt m one i else 0#64) 12 := by
    rw [imag,x]
    exact write_words_join _ _ 6 6 _ _
  have sameOne : ∀ i < 6, wordAt d one i = wordAt m one i := by
    intro i bound
    unfold wordAt
    apply read64_eq_of_cells
    intro j
    rw [initial]
    have loc := caller_region_contains_offset _ pool (8 * i+j.val)
      (by change _ < 48; have := j.isLt; omega)
    apply writeWords_outside
    have far : ¬(pointRegion dst).Contains (one+BitVec.ofNat 64 (8 * i)+BitVec.ofNat 64 j.val) :=
      fun clash => apart _ ⟨clash,by simpa only [BitVec.ofNat_add,BitVec.add_assoc] using loc⟩
    exact Nat.le_trans (by decide : 8*12 ≤ 288) (caller_outside_delta _ valid _ far)
  have next : e = writeWords m dst (fun i =>
        if i < 12 then (if i < 6 then wordAt m one i else 0#64)
        else wordAt m one (i-12)) 18 := by
    rw [y,write_words_replace _ _ 6 _ _ sameOne,initial]
    exact write_words_join _ _ 12 6 _ _
  rw [rest,next,show 144#64 = BitVec.ofNat 64 (8 * 18) from rfl,write_words_join _ _ 18 18]
  apply write_words_replace
  intro i fit
  unfold infinityWords
  by_cases first : i < 6
  · simp [first,show i < 12 by omega,show i < 18 by omega]
  · by_cases gap : i < 12
    · simp [first,gap,show i < 18 by omega,show ¬12 ≤ i by omega]
    · by_cases second : i < 18
      · simp [first,gap,second,show 12 ≤ i by omega]
      · simp [first,second]

#print axioms initialized_value
#print axioms init_memory
end Crypto.BlsG2Mul
