import Proofs.BlsG1Mul.X86OneCopyFrame
import Proofs.BlsG1Mul.InfinityCoordinates

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append stores_outside wordRegion read_stores infinityWord)
open Crypto.BlsG1Add.Standard.X86_64 (zWrites)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (G1 Fp)
set_option maxRecDepth 18000
set_option maxHeartbeats 350000

def upperOneWrites (value : Nat → Val) (n : Nat) : List (Fin 18 × Val) :=
  (oneWrites value n).map fun (i,v) => (⟨(i.val % 6)+6, by have := Nat.mod_lt i.val (by decide : 0 < 6); omega⟩,v)

theorem upper_one_writes (base : Val) (m : Arm64.Memory) (value : Nat → Val)
    (n : Nat) (bound : n ≤ 6) :
    storeWords (base+48#64) m (oneWrites value n) =
      storeWords base m (upperOneWrites value n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have small : k < 6 := by omega
    have addr : base+48#64+BitVec.ofNat 64 (8*k) = base+BitVec.ofNat 64 (8*(k+6)) := by
      rw [show 8*(k+6) = 48+8*k by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    unfold upperOneWrites
    rw [oneWrites, List.map_append, storeWords_append, storeWords_append, ih (by omega)]
    simp only [upperOneWrites, Nat.mod_eq_of_lt small, List.map_cons, List.map_nil, storeWords,
      wordRegion, Crypto.BlsFp12Conjugate.slice, pointRegion]
    rw [addr]

def infinityWrites (value : Nat → Val) : List (Fin 18 × Val) :=
  oneWrites value 6 ++ upperOneWrites value 6 ++ zWrites 6

theorem infinity_writes_word (base : Val) (m : Arm64.Memory) (value : Nat → Val)
    (valid : (pointRegion base).Valid) (i : Fin 18) :
    (storeWords base m (infinityWrites value)).read64 (base+BitVec.ofNat 64 (8 * (i.val : Nat))) =
      infinityWord value i := by
  have once : ((infinityWrites value).map Prod.fst).Nodup := by
    change ((infinityWrites (fun _ => 0#64)).map Prod.fst).Nodup
    decide +kernel
  have recorded : (i,infinityWord value i) ∈ infinityWrites value := by
    have layout : infinityWrites value = List.ofFn (fun i : Fin 18 => (i, infinityWord value i)) := by rfl
    rw [layout, List.mem_ofFn]
    exact ⟨i, rfl⟩
  exact read_stores valid m _ i _ once recorded

theorem infinity_value (initial final : Arm64.Memory) (pool work : Val)
    (valid : (pointRegion work).Valid)
    (known : final = storeWords work initial
      (infinityWrites (fun i => initial.read64 (pool+BitVec.ofNat 64 (8 * i))))) :
    pointValue (final) work =
      ((readWords initial pool).value,(readWords initial pool).value,0) := by
  let out := final
  have word (i : Fin 3) (j : Fin 6) :
      out.read64 (work+BitVec.ofNat 64 (48 * Fin.val i)+BitVec.ofNat 64 (8 * Fin.val j)) =
        if i.val < 2 then initial.read64 (pool+BitVec.ofNat 64 (8 * (j.val : Nat))) else 0#64 := by
    let index : Fin 18 := ⟨6 * Fin.val i+j.val,by have := i.isLt; have := j.isLt; omega⟩
    have hit := infinity_writes_word work initial
      (fun i => initial.read64 (pool+BitVec.ofNat 64 (8 * i))) valid index
    change _ = if i.val < 2 then initial.read64 (pool+BitVec.ofNat 64 (8 * (j.val : Nat))) else 0#64
    dsimp only [out]
    rw [known,BitVec.add_assoc,← BitVec.ofNat_add,
      show 48 * Fin.val i+8 * Fin.val j = 8 * (6 * Fin.val i+j.val) by omega,hit]
    unfold infinityWord
    have mod : (6 * Fin.val i+j.val)%6 = j.val := by omega
    have early : 6 * Fin.val i+j.val < 12 ↔ i.val < 2 := by have := j.isLt; omega
    simp only [index,mod,early]
  have lane0 : readWords out (work) = readWords initial pool := by
    simp only [readWords,Words.mk.injEq]
    exact ⟨(by simpa [] using word 0 0),
      (by simpa [] using word 0 1),
      (by simpa [] using word 0 2),
      (by simpa [] using word 0 3),
      (by simpa [] using word 0 4),
      (by simpa [] using word 0 5)⟩
  have lane1 : readWords out (work+48#64) = readWords initial pool := by
    simp only [readWords,Words.mk.injEq]
    exact ⟨(by simpa [] using word 1 0),
      (by simpa [] using word 1 1),
      (by simpa [] using word 1 2),
      (by simpa [] using word 1 3),
      (by simpa [] using word 1 4),
      (by simpa [] using word 1 5)⟩
  have lane2 : readWords out (work+96#64) = ⟨0#64,0#64,0#64,0#64,0#64,0#64⟩ := by
    simp only [readWords,Words.mk.injEq]
    exact ⟨(by simpa [] using word 2 0),
      (by simpa [] using word 2 1),
      (by simpa [] using word 2 2),
      (by simpa [] using word 2 3),
      (by simpa [] using word 2 4),
      (by simpa [] using word 2 5)⟩
  unfold pointValue BlsFp2Mul.fieldValue
  change ((readWords out (work)).value,(readWords out (work+48#64)).value,
    (readWords out (work+96#64)).value) = _
  rw [lane0,lane1,lane2]
  rfl
theorem infinity_value_canonical (initial final : Arm64.Memory) (pool work : Val)
    (valid : (pointRegion work).Valid)
    (literal : (readWords initial pool).value = 2^384 % modulus)
    (known : final = storeWords work initial
      (infinityWrites (fun i => initial.read64 (pool+BitVec.ofNat 64 (8 * i))))) :
    pointValue final work = coordinates (G1.zero : G1 Fp) := by
  rw [infinity_value initial final pool work valid known, literal, Crypto.BlsG1Mul.infinity_coordinates]

#print axioms infinity_value_canonical
#print axioms upper_one_writes
#print axioms infinity_writes_word
end Crypto.BlsG1Mul.Standard.X86_64
