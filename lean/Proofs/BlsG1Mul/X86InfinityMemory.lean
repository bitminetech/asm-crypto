import Proofs.BlsG1Mul.X86OneCopyFrame

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append stores_outside wordRegion read_stores infinityWord)
open Crypto.BlsG1Add.Standard.X86_64 (zWrites)
open Crypto.BlsG1Double (pointRegion)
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

#print axioms upper_one_writes
#print axioms infinity_writes_word
end Crypto.BlsG1Mul.Standard.X86_64
