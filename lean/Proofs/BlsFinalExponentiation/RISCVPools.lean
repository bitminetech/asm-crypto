import Proofs.BlsFinalExponentiation.RISCVResources
import Proofs.BlsFinalExponentiation.ARMStable

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp12Frobenius.ARM64.TableSnapshot (read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

variable {start s : CPU} {m n : Arm64.Memory} {r : Region}

def Agree (start : CPU) (m n : Arm64.Memory) := ∀ p, Constant start p → m.cells p = n.cells p
def Stable (m n : Arm64.Memory) (r : Region) := ∀ p, r.Contains p → m.cells p = n.cells p

theorem Stable.word48 (same : Stable m n r) (valid : r.Valid) (size : 56 ≤ r.bytes) :
    m.read64 (r.base + 48#64) = n.read64 (r.base + 48#64) := read64 valid same 48 size

theorem Stable.limbs (same : Stable m n r) (valid : r.Valid) (size : 48 ≤ r.bytes) :
    readLimbs m r.base = readLimbs n r.base := ARM64.field_fixed valid same size

theorem Stable.words (same : Stable m n r) (valid : r.Valid) (size : 48 ≤ r.bytes) :
    readWords m r.base = readWords n r.base := ARM64.field_fixed valid same size

theorem pool_room (s : CPU) (op : BlsFp2MulStandard.Operation) :
    48 ≤ (BlsFp2MulStandard.RISCV64.constants s op).bytes := by
  cases op <;> exact of_decide_eq_true rfl

theorem pool_large (s : CPU) :
    56 ≤ (BlsFp2MulStandard.RISCV64.constants s .multiply).bytes := by exact le_refl _

open Crypto.BlsFp12MulStandard.RISCV64 (arithmeticPool localPool) in
theorem Agree.multiply (agree : Agree start m n) (pc : s.pc = (multiplyAnchor start).pc)
    (t : BlsFp12MulStandard.RISCV64.FinalTables s n) : BlsFp12MulStandard.RISCV64.FinalTables s m := by
  have ar (op) : Stable m n (arithmeticPool s op) :=
    fun p hit => agree p (.multiply pc (.inl ⟨op,hit⟩))
  have lp (op) : Stable m n (localPool s op) :=
    fun p hit => agree p (.multiply pc (.inr ⟨op,hit⟩))
  refine ⟨t.arithmetic,?_,?_,t.localWindow,?_⟩
  · intro op
    exact ((ar op).limbs ((t.arithmetic op).extent) (pool_room _ _)).trans (t.arithmeticMatch op)
  · exact ((ar .multiply).word48 (t.arithmetic .multiply).extent (le_refl _)).trans t.arithmeticInverse
  · intro op
    exact ((lp op).limbs ((t.localWindow op).extent) (by cases op <;> first | exact Nat.le_refl 48 | (rename_i b; cases b <;> exact Nat.le_refl 48))).trans
      (t.localMatch op)

section
open Crypto.BlsFp12Inverse.RISCV64 (arithmeticPool localPool nested)
open Crypto.BlsFp2Inverse.RISCV64 (poolArea addArea negArea oneArea exponentArea)

theorem Agree.inverse (agree : Agree start m n) (pc : s.pc = (inverseAnchor start).pc)
    (t : BlsFp12Inverse.RISCV64.FinalTables s n) : BlsFp12Inverse.RISCV64.FinalTables s m := by
  have ar (inv : Bool) (op) : Stable m n (arithmeticPool s inv op) := by
    intro p hit
    cases inv
    · exact agree p (.inverse pc (.inr (.inl ⟨op,hit⟩)))
    · exact agree p (.inverse pc (.inl (.inr ⟨op,hit⟩)))
  have lp (op) : Stable m n (localPool s op) :=
    fun p hit => agree p (.inverse pc (.inr (.inr ⟨op,hit⟩)))
  let base := BlsFp6Inverse.RISCV64.inverseBase (nested s)
  have upper (p : Addr) (h : BlsFp2Inverse.RISCV64.constants base p) :=
    agree p (.inverse pc (.inl (.inl h)))
  have exp : Stable m n (exponentArea base) := fun p hit => upper p (.inl hit)
  have one : Stable m n (oneArea base) := fun p hit => upper p (.inr (.inl hit))
  have plus : Stable m n (addArea base) := fun p hit => upper p (.inr (.inr (.inr (.inl hit))))
  have neg : Stable m n (negArea base) := fun p hit => upper p (.inr (.inr (.inr (.inr hit))))
  have main : Stable m n (poolArea base) := fun p hit => upper p (.inr (.inr (.inl hit)))
  refine ⟨t.exponent,t.pool,t.addPool,t.negPool,t.one,
    t.arithmetic,?_,?_,t.localWindow,?_,?_,?_,?_,?_,?_,?_⟩
  · intro inv op
    exact ((ar inv op).limbs ((t.arithmetic inv op).extent) (by cases inv <;> exact pool_room _ _)).trans
      (t.arithmeticMatch inv op)
  · intro inv
    exact ((ar inv _).word48 ((t.arithmetic inv _).extent) (by cases inv <;> exact pool_large _)).trans
      (t.arithmeticInverse inv)
  · intro op
    exact ((lp op).limbs ((t.localWindow op).extent) (by cases op <;> first | exact Nat.le_refl 48 | (rename_i b; cases b <;> exact Nat.le_refl 48))).trans
      (t.localMatch op)
  · rw [exp.limbs t.exponent.extent (le_refl _)]
    exact t.exponentMatch
  · rw [one.limbs t.one.extent (le_refl _)]
    exact t.oneMatch
  · exact (plus.limbs t.addPool.extent (le_refl _)).trans t.addMatch
  · exact (neg.limbs t.negPool.extent (le_refl _)).trans t.negMatch
  · exact (main.limbs t.pool.extent (by exact of_decide_eq_true rfl)).trans t.poolMatch
  · exact (main.word48 t.pool.extent (le_refl _)).trans t.inverseMatch

end

open Crypto.BlsFp12CyclotomicPow.RISCV64 (constantRegion) in
theorem Agree.power (agree : Agree start m n) (pc : s.pc = (powerAnchor start).pc)
    (t : BlsFp12CyclotomicPow.RISCV64.FinalTables s n) : BlsFp12CyclotomicPow.RISCV64.FinalTables s m := by
  have eq (i) : Stable m n (constantRegion s i) := fun p hit => agree p (.power pc i hit)
  refine ⟨t.constantsRAM,t.constantsAligned,t.constantsValid,?_,?_,?_,t.localAligned,?_⟩
  · rw [(eq .one).words (t.constantsValid _) (le_refl _)]
    exact t.identity
  · intro sq op
    exact ((eq (if sq then .squarePool op else .multiplyPool op)).limbs (t.constantsValid _)
      (by cases sq <;> exact pool_room _ _)).trans (t.modulus sq op)
  · intro op
    exact ((eq (.localPool op)).limbs (t.constantsValid _)
      (by cases op <;> first | exact Nat.le_refl 48 | (rename_i b; cases b <;> exact Nat.le_refl 48))).trans (t.localMatch op)
  · intro sq
    exact ((eq (if sq then .squarePool .multiply else .multiplyPool .multiply)).word48
      (t.constantsValid _) (by cases sq <;> exact pool_large _)).trans (t.inverse sq)

end Crypto.BlsFinalExponentiation.RISCV64
