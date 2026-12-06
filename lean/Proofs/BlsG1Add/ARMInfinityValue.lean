import Proofs.BlsG1Add.ARMInfinityFill
import Proofs.BlsG1Add.ARMSelectorOutput

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 384

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (G1 Fp)

attribute [local irreducible] storeWords fillPlan

theorem filled_infinity (s : State) (rights : FillRights s) :
    pointValue (Crypto.ARM64.Imported.runDecoded materialize s).mem (infinityDst s) =
      ((readWords s.mem (poolPtr s)).value, (readWords s.mem (poolPtr s)).value, 0) := by
  have run := fill_result s rights 3 (by decide)
  rw [materialize_pairs, run.mem]
  let out := storeWords (infinityDst s) s.mem (fillPlan (poolWord s) 3)
  have word (i : Fin 18) :
      out.read64 (infinityDst s + BitVec.ofNat 64 (8*(Fin.val i))) = infinityWord (poolWord s) i :=
    read_stores rights.targetValid _ _ i _ (fill_unique _) (fill_member _ i)
  have lane (i : Fin 3) (j : Fin 6) :
      out.read64 (infinityDst s + BitVec.ofNat 64 (48*i.val) + BitVec.ofNat 64 (8*j.val)) =
        if i.val < 2 then poolWord s j.val else 0#64 := by
    let index : Fin 18 := ⟨6*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩
    have addr : 48*i.val+8*j.val = 8*(6*i.val+j.val) := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, addr, word index]
    unfold infinityWord
    change (if 6*i.val+j.val < 12 then poolWord s ((6*i.val+j.val)%6) else 0#64) = _
    have mod : (6*i.val+j.val)%6 = j.val := by omega
    have inside : 6*i.val+j.val < 12 ↔ i.val < 2 := by have := j.isLt; omega
    simp only [mod, inside]
  have lane0 : readWords out (infinityDst s) = readWords s.mem (poolPtr s) := by
    simp only [readWords, Words.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | simpa [poolWord] using lane 0 0
      | simpa [poolWord] using lane 0 1
      | simpa [poolWord] using lane 0 2
      | simpa [poolWord] using lane 0 3
      | simpa [poolWord] using lane 0 4
      | simpa [poolWord] using lane 0 5
  have lane1 : readWords out (infinityDst s+48#64) = readWords s.mem (poolPtr s) := by
    simp only [readWords, Words.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | simpa [poolWord] using lane 1 0
      | simpa [poolWord] using lane 1 1
      | simpa [poolWord] using lane 1 2
      | simpa [poolWord] using lane 1 3
      | simpa [poolWord] using lane 1 4
      | simpa [poolWord] using lane 1 5
  have lane2 : readWords out (infinityDst s+96#64) =
      ⟨0#64,0#64,0#64,0#64,0#64,0#64⟩ := by
    simp only [readWords, Words.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | simpa using lane 2 0
      | simpa using lane 2 1
      | simpa using lane 2 2
      | simpa using lane 2 3
      | simpa using lane 2 4
      | simpa using lane 2 5
  unfold pointValue BlsFp2Mul.fieldValue
  change ((readWords out (infinityDst s)).value,
    (readWords out (infinityDst s+48#64)).value, (readWords out (infinityDst s+96#64)).value) = _
  rw [lane0, lane1, lane2]
  rfl

theorem infinity_coordinates :
    coordinates (G1.zero : G1 Fp) = (2^384%modulus, 2^384%modulus, 0) := by
  decide +kernel

theorem filled_zero (s : State) (rights : FillRights s)
    (one : (readWords s.mem (poolPtr s)).value = 2^384%modulus) :
    pointValue (Crypto.ARM64.Imported.runDecoded materialize s).mem (infinityDst s) =
      coordinates (G1.zero : G1 Fp) := by
  rw [filled_infinity s rights, one, infinity_coordinates]

end Crypto.BlsG1Add.ARM64
