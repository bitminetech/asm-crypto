import Proofs.BlsG1Mul.X86OneCopy

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append wordRegion word_store_outside)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem one_writes_outside (base : Val) (m : Arm64.Memory) (value : Nat → Val)
    (valid : (⟨base,48⟩ : Region).Valid) (n : Nat) (bound : n ≤ 6)
    (p : Val) (away : ¬(⟨base,48⟩ : Region).Contains p) :
    (storeWords base m (oneWrites value n)).cells p = m.cells p := by
  induction n generalizing m with
  | zero => rfl
  | succ k ih =>
    have small : k < 6 := by omega
    let i : Fin 18 := ⟨k,by omega⟩
    have shape : wordRegion base i = slice (⟨base,48⟩ : Region) (8*k) 8 := by
      simp [wordRegion,slice,i,Crypto.BlsG1Double.pointRegion]
    have fit : 8*k+8 ≤ (⟨base,48⟩ : Region).bytes := by change _ ≤ 48; omega
    have v := slice_valid (⟨base,48⟩ : Region) (8*k) 8 valid fit (by decide)
    have outside : ¬(wordRegion base i).Contains p := by
      rw [shape]
      intro hit
      exact away (slice_inside _ _ _ valid fit (by decide) p hit)
    have wordValid : (wordRegion base i).Valid := by rw [shape]; exact v
    rw [oneWrites]
    simp only [Nat.mod_eq_of_lt small]
    change (storeWords base m (oneWrites value k ++ [(i, value k)])).cells p = m.cells p
    rw [storeWords_append]
    change ((storeWords base m (oneWrites value k)).write64 (wordRegion base i).base (value k)).cells p = m.cells p
    exact (word_store_outside _ _ _ wordValid outside).trans (ih m (by omega))

#print axioms one_writes_outside
end Crypto.BlsG1Mul.Standard.X86_64
