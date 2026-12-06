import Proofs.BlsG1AddAffine.MemoryPlan
import Proofs.BlsG1Double.Representation

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1AddAffine

open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (coordinates pointInput readPoint pointValue decode Operation)
open Crypto.BlsFp6Mul (fromFp fromFp_toFp)
open Crypto.BlsFpNeg (modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldValue)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)

def readAffine (memory : Arm64.Memory) (address : Word) : AffinePoint :=
  ⟨(readWords memory address).bytes, (readWords memory (address + 48)).bytes⟩

theorem native_first (l : Layout) (m : Arm64.Memory) (canonical : ∀ i, inputValue l m false i < modulus) :
    fromFp ∘ pointInput (decode (readPoint m l.first)) = inputValue l m false :=
  BlsG1Double.native_inputs ⟨l.first, l.destination, l.work, l.spill⟩ m canonical

theorem native_second (l : Layout) (m : Arm64.Memory) (canonical : ∀ i, inputValue l m true i < modulus) :
    fromFp ∘ affineInput (decodeAffine (readAffine m l.second)) = inputValue l m true := by
  funext i
  fin_cases i
  · have valid := canonical (0 : Fin 2)
    change fieldValue m (l.second + 0#64) < modulus at valid
    rw [BitVec.add_zero] at valid
    change fromFp (BlsFp6Mul.toFp (ofLE (readWords m l.second).bytes)) = fieldValue m (l.second + 0#64)
    rw [ofLE_words, fromFp_toFp, BitVec.add_zero]
    exact Nat.mod_eq_of_lt valid
  · have valid := canonical (1 : Fin 2)
    change fieldValue m (l.second + 48#64) < modulus at valid
    change fromFp (BlsFp6Mul.toFp (ofLE (readWords m (l.second + 48#64)).bytes)) =
      fieldValue m (l.second + 48#64)
    rw [ofLE_words, fromFp_toFp]
    exact Nat.mod_eq_of_lt valid

def projectionValues (l : Layout) (m : Arm64.Memory) : Nat × Nat :=
  let p := decode (readPoint m l.first)
  let q := decodeAffine (readAffine m l.second)
  (fromFp (projectedX p q), fromFp (projectedY p q))

def genericValues (l : Layout) (m : Arm64.Memory) : Nat × Nat × Nat :=
  coordinates (polynomial (decode (readPoint m l.first)) (decodeAffine (readAffine m l.second)))

theorem projection_plan (l : Layout) (m : Arm64.Memory)
    (canonical : ∀ second i, inputValue l m second i < modulus) :
    ∃ work, runPlan Operation.residue (inputValue l m false) (inputValue l m true)
        (fun _ => none) projectionStages = some work ∧ projected work = some (projectionValues l m) := by
  let p := decode (readPoint m l.first)
  let q := decodeAffine (readAffine m l.second)
  obtain ⟨fieldWork, done, result⟩ := Option.bind_eq_some_iff.mp (projections p q fun _ => none)
  refine ⟨fun i => (fieldWork i).map fromFp, ?_, ?_⟩
  · rw [← native_first l m (canonical false), ← native_second l m (canonical true)]
    change runPlan _ _ _ (fun i => (none : Option Fp).map fromFp) _ = _
    rw [runPlan_map, done]
    rfl
  · unfold projected at result ⊢
    cases h₁ : fieldWork 1 <;> cases h₂ : fieldWork 2 <;> simp_all [projectionValues, p, q]

theorem generic_plan (l : Layout) (m : Arm64.Memory)
    (canonical : ∀ second i, inputValue l m second i < modulus) :
    ∃ work, runPlan Operation.residue (inputValue l m false) (inputValue l m true)
        (fun _ => none) (projectionStages ++ genericStages) = some work ∧ result work = some (genericValues l m) := by
  let p := decode (readPoint m l.first)
  let q := decodeAffine (readAffine m l.second)
  obtain ⟨fieldWork, done, outputs⟩ := Option.bind_eq_some_iff.mp (generic_result p q fun _ => none)
  refine ⟨fun i => (fieldWork i).map fromFp, ?_, ?_⟩
  · rw [← native_first l m (canonical false), ← native_second l m (canonical true)]
    change runPlan _ _ _ (fun i => (none : Option Fp).map fromFp) _ = _
    rw [runPlan_map, done]
    rfl
  · unfold result at outputs ⊢
    cases h₁ : fieldWork 10 <;> cases h₂ : fieldWork 11 <;> cases h₃ : fieldWork 12 <;>
      simp_all [genericValues, coordinates, p, q]

theorem native_reference (l : Layout) (m : Arm64.Memory)
    (canonical : ∀ second i, inputValue l m second i < modulus) :
    reference (readPoint m l.first) (readAffine m l.second) =
      if inputValue l m false (2 : Fin 3) == 0 then coordinates (decodeAffine (readAffine m l.second)) else
      if inputValue l m false (0 : Fin 3) == (projectionValues l m).1 then
        if inputValue l m false (1 : Fin 3) == (projectionValues l m).2 then BlsG1Double.reference (readPoint m l.first)
        else coordinates (G1.zero : G1 Fp)
      else genericValues l m := by
  let p := decode (readPoint m l.first)
  let q := decodeAffine (readAffine m l.second)
  have input := native_first l m (canonical false)
  have x : fromFp p.x = inputValue l m false (0 : Fin 3) := congrFun input 0
  have y : fromFp p.y = inputValue l m false (1 : Fin 3) := congrFun input 1
  have z : fromFp p.z = inputValue l m false (2 : Fin 3) := congrFun input 2
  have beq (a b : Fp) : FieldOps.beq a b = (fromFp a == fromFp b) := by
    change a.beq b = _
    rw [Bool.eq_iff_iff, Fp.beq_iff, beq_iff_eq]
    refine ⟨fun h => congrArg fromFp h, ?_⟩
    intro h
    cases a with
    | mk aw ha =>
      cases b with
      | mk bw hb =>
        have words : aw = bw := EthLib.Cryptography.Montgomery.Limbs.val_injective h
        cases words
        rfl
  change coordinates (G1.add p q) = _
  rw [selected_formula p q (decodeAffine_normalized _), BlsG1Double.zero_predicate, z, beq, beq, x, y]
  simp only [projectionValues, p, q]
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

end Crypto.BlsG1AddAffine
