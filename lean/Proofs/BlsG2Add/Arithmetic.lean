import Reference.BlsG2Add
import Proofs.BlsG1Double.Curve

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

namespace Crypto.BlsG2Add

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2)
open scoped EthLib.Cryptography.Bls.Fp

structure Projected where
  z1z1 : Fp2
  z2z2 : Fp2
  u1 : Fp2
  u2 : Fp2
  s1 : Fp2
  s2 : Fp2

def project (p q : G2) : Projected :=
  let z1z1 := p.z * p.z
  let z2z2 := q.z * q.z
  ⟨z1z1, z2z2, p.x * z2z2, q.x * z1z1, (p.y * q.z) * z2z2, (q.y * p.z) * z1z1⟩

/-- The result of the ordinary branch before the native selection. -/
def polynomial (p q : G2) : G2 :=
  let v := project p q
  let h := v.u2 - v.u1
  let i := (h + h) * (h + h)
  let j := h * i
  let r := (v.s2 - v.s1) + (v.s2 - v.s1)
  let t := v.u1 * i
  let x := r * r - j - t - t
  ⟨x, r * (t - x) - (v.s1 + v.s1) * j,
    ((p.z + q.z) * (p.z + q.z) - v.z1z1 - v.z2z2) * h⟩

private theorem sub_twice (a b c : Fp2) : a - b - c = a - (b + c) := by
  apply congrArg₂ EthLib.Cryptography.Fp2.mk
  · change a.c0 - b.c0 - c.c0 = a.c0 - (b.c0 + c.c0)
    exact sub_sub _ _ _
  · change a.c1 - b.c1 - c.c1 = a.c1 - (b.c1 + c.c1)
    exact sub_sub _ _ _

private theorem mul_one_ext (a : Fp2) : a * 1 = a := by
  cases a with
  | mk a₀ a₁ =>
    apply congrArg₂ EthLib.Cryptography.Fp2.mk
    · change a₀ * 1 - a₁ * 0 = a₀
      simp
    · change a₀ * 0 + a₁ * 1 = a₁
      simp

private theorem mixed_z (a : Fp2) : (a + 1) * (a + 1) - a * a - 1 = a + a := by
  apply congrArg₂ EthLib.Cryptography.Fp2.mk
  · change (a.c0 + 1) * (a.c0 + 1) - (a.c1 + 0) * (a.c1 + 0) -
      (a.c0 * a.c0 - a.c1 * a.c1) - 1 = a.c0 + a.c0
    ring
  · change (a.c0 + 1) * (a.c1 + 0) + (a.c1 + 0) * (a.c0 + 1) -
      (a.c0 * a.c1 + a.c1 * a.c0) - 0 = a.c1 + a.c1
    ring

theorem equal_iff {a b : Fp2} : FieldOps.beq a b = true ↔ a = b := by
  change (a.c0.beq b.c0 && a.c1.beq b.c1) = true ↔ a = b
  rw [Bool.and_eq_true,Fp.beq_iff,Fp.beq_iff]
  cases a
  cases b
  simp

private theorem mixed_generic (p q : G2) (z : q.z = 1) :
    G1.addMixed p q = G1.addGeneral p q := by
  obtain ⟨x, y, qz⟩ := q
  change qz = 1 at z
  subst qz
  unfold G1.addMixed G1.addGeneral
  dsimp only
  simp only [mul_one_ext,mixed_z]

theorem general_formula (p q : G2) :
    G1.addGeneral p q =
      if FieldOps.beq (project p q).u1 (project p q).u2 then
        if FieldOps.beq (project p q).s1 (project p q).s2 then p.double else G1.zero
      else polynomial p q := by
  simp only [G1.addGeneral, polynomial, project, ← sub_twice]
  split <;> rfl

theorem selected_formula (p q : G2) :
    G1.add p q =
      if FieldOps.isZero p.z then q else
      if FieldOps.isZero q.z then p else
      if FieldOps.beq (project p q).u1 (project p q).u2 then
        if FieldOps.beq (project p q).s1 (project p q).s2 then p.double else G1.zero
      else polynomial p q := by
  unfold G1.add
  rw [← general_formula]
  split
  · rfl
  · split
    · rfl
    · split
      · rename_i same
        apply mixed_generic
        exact equal_iff.mp same
      · rfl

end Crypto.BlsG2Add
