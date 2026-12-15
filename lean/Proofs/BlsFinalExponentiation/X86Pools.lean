import Proofs.BlsFinalExponentiation.X86Stable

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline

variable [FeatureProfile] {start s : Cpu} {m n : Mem}

open Crypto.BlsFp12MulStandard.X86_64 (arithmeticPool localPool) in
theorem Agree.multiply (agree : Agree start m n) (pc : s.rip = (multiplyAnchor start).rip)
    (t : BlsFp12MulStandard.X86_64.FinalTables s n) : BlsFp12MulStandard.X86_64.FinalTables s m := by
  have ar (op) : Stable m n (arithmeticPool s op) :=
    fun p hit => agree p (.multiply pc (.inl ⟨op,hit⟩))
  have lp (op) : Stable m n (localPool s op) :=
    fun p hit => agree p (.multiply pc (.inr ⟨op,hit⟩))
  refine ⟨t.arithmeticValid,?_,?_,t.localExtent,t.localAligned,?_,t.canonicalTarget,t.canonicalLink⟩
  · intro op
    exact ((ar op).limbs (t.arithmeticValid op) (pool_room _ _ _)).trans (t.arithmeticMatch op)
  · exact ((ar _).word48 (t.arithmeticValid _) (pool_large _ _)).trans t.arithmeticInverse
  · intro op
    exact ((lp op).limbs (t.localExtent op) (by cases op <;> try (rename_i b; cases b) <;> exact le_refl _)).trans
      (t.localMatch op)

private theorem fp2pool (fast : Bool) (base : Val) :
    (BlsFp2Inverse.X86_64.pool fast base).bytes = 56 := by cases fast <;> rfl

section
open scoped Crypto.BlsFp12Inverse.X86_64
open Crypto.BlsFp12Inverse.X86_64 (arithmeticPool localPool nested)
open Crypto.BlsFp2Inverse.X86_64 (pool addPool negPool oneArea exponentArea)

theorem Agree.inverse (agree : Agree start m n) (pc : s.rip = (inverseAnchor start).rip)
    (t : BlsFp12Inverse.X86_64.FinalTables s n) : BlsFp12Inverse.X86_64.FinalTables s m := by
  have ar (inv : Bool) (op) : Stable m n (arithmeticPool s inv op) := by
    intro p hit
    cases inv
    · exact agree p (.inverse pc (.inr (.inl ⟨op,hit⟩)))
    · exact agree p (.inverse pc (.inl (.inr ⟨op,hit⟩)))
  have lp (op) : Stable m n (localPool s op) :=
    fun p hit => agree p (.inverse pc (.inr (.inr ⟨op,hit⟩)))
  let base := BlsFp6Inverse.X86_64.inverseBase (nested s)
  let fast := BlsFp12Inverse.X86_64.hasADX
  have upper (p : Val) (h : BlsFp2Inverse.X86_64.constants fast base p) :=
    agree p (.inverse pc (.inl (.inl h)))
  have exp : Stable m n (exponentArea fast base) := fun p hit => upper p (.inl hit)
  have one : Stable m n (oneArea fast base) := fun p hit => upper p (.inr (.inl hit))
  have plus : Stable m n (addPool fast base) := fun p hit => upper p (.inr (.inr (.inr (.inl hit))))
  have neg : Stable m n (negPool fast base) := fun p hit => upper p (.inr (.inr (.inr (.inr hit))))
  have main : Stable m n (pool fast base) := fun p hit => upper p (.inr (.inr (.inl hit)))
  refine ⟨t.addValid,t.negValid,t.poolValid,t.exponentValid,t.oneValid,t.poolAligned,t.exponentAligned,
    t.arithmeticValid,?_,?_,t.localExtent,t.localAligned,?_,t.canonicalTarget,t.canonicalLink,?_,?_,?_,?_,?_,?_⟩
  · intro inv op
    exact ((ar inv op).limbs (t.arithmeticValid inv op) (by cases inv <;> exact pool_room _ _ _)).trans
      (t.arithmeticMatch inv op)
  · intro inv
    exact ((ar inv _).word48 (t.arithmeticValid inv _) (by cases inv <;> exact pool_large _ _)).trans
      (t.arithmeticInverse inv)
  · intro op
    exact ((lp op).limbs (t.localExtent op) (by cases op <;> try (rename_i b; cases b) <;> exact le_refl _)).trans
      (t.localMatch op)
  · rw [exp.limbs t.exponentValid (le_refl _)]
    exact t.exponentMatch
  · rw [one.limbs t.oneValid (le_refl _)]
    exact t.oneMatch
  · exact (plus.limbs t.addValid (le_refl _)).trans t.addMatch
  · exact (neg.limbs t.negValid (le_refl _)).trans t.negMatch
  · exact (main.limbs t.poolValid (by rw [fp2pool]; decide)).trans t.poolMatch
  · exact (main.word48 t.poolValid (fp2pool _ _).ge).trans t.inverseMatch

end

open Crypto.BlsFp12CyclotomicPow.X86_64 (constantRegion) in
theorem Agree.power (agree : Agree start m n) (pc : s.rip = (powerAnchor start).rip)
    (t : BlsFp12CyclotomicPow.X86_64.FinalTables s n) : BlsFp12CyclotomicPow.X86_64.FinalTables s m := by
  have eq (i) : Stable m n (constantRegion s i) := fun p hit => agree p (.power pc i hit)
  refine ⟨t.constantsValid,t.squareTargets,t.squareLinks,t.multiplyTargets,t.multiplyLinks,?_,?_,?_,t.localAligned,?_⟩
  · rw [(eq .one).words (t.constantsValid _) (le_refl _)]
    exact t.identity
  · intro sq op
    exact ((eq (if sq then .squarePool op else .multiplyPool op)).limbs (t.constantsValid _)
      (by cases sq <;> exact pool_room _ _ _)).trans (t.modulus sq op)
  · intro op
    exact ((eq (.localPool op)).limbs (t.constantsValid _)
      (by cases op <;> try (rename_i b; cases b) <;> exact le_refl _)).trans (t.localMatch op)
  · intro sq
    exact ((eq (if sq then .squarePool .multiply else .multiplyPool .multiply)).word48
      (t.constantsValid _) (by cases sq <;> exact pool_large _ _)).trans (t.inverse sq)

end Crypto.BlsFinalExponentiation.X86_64
