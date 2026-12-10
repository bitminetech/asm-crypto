import Proofs.BlsG1InSubgroup.ARMFieldPlan

set_option maxRecDepth 15000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

theorem initial_values {base : Word} {s : State} {p q : G1 Fp}
    (input : pointValue s.mem (s.readReg64 .x19) = coordinates p)
    (product : pointValue s.mem s.sp = coordinates q)
    (beta : fieldValue s.mem ((betaLiteral base).base) = fromFp G1.beta) :
    Realizes base s (initialValues p q) := by
  intro operand _ v matchVal
  have x := congrArg (fun r : Nat × Nat × Nat => r.1) input
  have y := congrArg (fun r : Nat × Nat × Nat => r.2.1) input
  have z := congrArg (fun r : Nat × Nat × Nat => r.2.2) input
  have X := congrArg (fun r : Nat × Nat × Nat => r.1) product
  have Y := congrArg (fun r : Nat × Nat × Nat => r.2.1) product
  have Z := congrArg (fun r : Nat × Nat × Nat => r.2.2) product
  cases operand with
  | input off =>
    by_cases h0 : off = 0#12
    · subst off
      have represented : p.x = v := Option.some.inj matchVal
      rw [← represented]
      simpa only [Operand.location,show (0#12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero] using x
    by_cases h1 : off = 48#12
    · subst off
      have represented : p.y = v := Option.some.inj matchVal
      rw [← represented]
      exact y
    by_cases h2 : off = 96#12
    · subst off
      have represented : p.z = v := Option.some.inj matchVal
      rw [← represented]
      exact z
    · simp [initialValues,h0,h1,h2] at matchVal
  | stack off =>
    by_cases h0 : off = 0#12
    · subst off
      have represented : q.x = v := Option.some.inj matchVal
      rw [← represented]
      simpa only [Operand.location,show (0#12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero] using X
    by_cases h1 : off = 48#12
    · subst off
      have represented : q.y = v := Option.some.inj matchVal
      rw [← represented]
      exact Y
    by_cases h2 : off = 96#12
    · subst off
      have represented : q.z = v := Option.some.inj matchVal
      rw [← represented]
      exact Z
    · simp [initialValues,h0,h1,h2] at matchVal
  | beta =>
    have represented : G1.beta = v := Option.some.inj matchVal
    exact represented ▸ beta

theorem fp_eq_word (a b : Fp) : (fromFp a == fromFp b) = FieldOps.beq a b := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  change fromFp a = fromFp b ↔ a.beq b = true
  rw [Fp.beq_iff]
  exact ⟨fun h => BlsFpSqrt.fromFp_injective h,congrArg fromFp⟩

theorem fp_zero_word (a : Fp) : (fromFp a == 0) = FieldOps.isZero a := by
  have zero : fromFp (0 : Fp) = 0 := rfl
  rw [← zero,fp_eq_word]
  apply Bool.eq_iff_iff.mpr
  change a.beq 0 = true ↔ a.isZero = true
  rw [Fp.beq_iff,Fp.isZero_iff]

theorem checked_x {base : Word} {s : State} {p q : G1 Fp}
    (values : Realizes base s (xValues p q)) :
    (fieldValue s.mem (s.sp+288#64) == fieldValue s.mem (s.sp+240#64)) =
      FieldOps.beq ((G1.beta * p.x) * (q.z*q.z)) (q.x*(p.z*p.z)) := by
  have left : fieldValue s.mem (s.sp+288#64) = fromFp ((p.x * G1.beta) * (q.z*q.z)) :=
    values (.stack 288) (by simp [Operand.slot,operandFits]) _ rfl
  have right : fieldValue s.mem (s.sp+240#64) = fromFp (q.x*(p.z*p.z)) :=
    values (.stack 240) (by simp [Operand.slot,operandFits]) _ rfl
  rw [left,right,fp_eq_word,mul_comm p.x G1.beta]

theorem checked_y {base : Word} {s : State} {p q : G1 Fp}
    (values : Realizes base s (yValues p q)) :
    (fieldValue s.mem (s.sp+144#64) == 0) =
      FieldOps.isZero (p.y*((q.z*q.z)*q.z)+q.y*((p.z*p.z)*p.z)) := by
  have value : fieldValue s.mem (s.sp+144#64) = fromFp (p.y*((q.z*q.z)*q.z)+q.y*((p.z*p.z)*p.z)) :=
    values (.stack 144) (by simp [Operand.slot,operandFits]) _ rfl
  rw [value,fp_zero_word]

end Crypto.BlsG1InSubgroup.ARM64
