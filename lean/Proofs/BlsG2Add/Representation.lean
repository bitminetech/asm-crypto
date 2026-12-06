import Proofs.BlsG2Add.MemoryPlan
import Proofs.BlsG2Add.Selection

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG2Add

open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (Pair Coordinates coordinates decode pointInput readPoint residue)
open Crypto.BlsFp6Mul (fromFp2 reduced)
open Crypto.BlsG2Neg (Point)
open EthLib.Cryptography.Bls (Fp2 G2)

private def asSingle (l : Layout) (side : Bool) : BlsG2Double.Layout :=
  ⟨source l side,l.destination,l.work,l.spill⟩

theorem input_canonical (l : Layout) (m : Arm64.Memory) (side : Bool)
    (valid : ∀ i, reduced (inputValue l m side i)) : Crypto.BlsG2Neg.Valid (readPoint m (source l side)) :=
  BlsG2Double.input_canonical (asSingle l side) m valid

theorem native_inputs (l : Layout) (m : Arm64.Memory) (side : Bool)
    (valid : ∀ i, reduced (inputValue l m side i)) :
    fromFp2 ∘ pointInput (decode (readPoint m (source l side))) = inputValue l m side :=
  BlsG2Double.native_inputs (asSingle l side) m valid

def projectionValues (p q : G2) : Pair × Pair × Pair × Pair :=
  let v := project p q
  (fromFp2 v.u1,fromFp2 v.u2,fromFp2 v.s1,fromFp2 v.s2)

private theorem map_projected (w : Fin 11 → Option Fp2) :
    projected (fun i => (w i).map fromFp2) =
      (projected w).map (fun (a,b,c,d) => (fromFp2 a,fromFp2 b,fromFp2 c,fromFp2 d)) := by
  unfold projected
  cases a : w 2 <;> cases b : w 3 <;> cases c : w 4 <;> cases d : w 5 <;> simp [a,b,c,d]

private theorem map_result (w : Fin 11 → Option Fp2) :
    result (fun i => (w i).map fromFp2) =
      (result w).map (fun (a,b,c) => (fromFp2 a,fromFp2 b,fromFp2 c)) := by
  unfold result
  cases a : w 8 <;> cases b : w 9 <;> cases c : w 10 <;> simp [a,b,c]

theorem runPlan_append {α : Type} (op : Crypto.BlsG1Double.Operation → α → α → α)
    (a b : Fin 3 → α) (w : Fin 11 → Option α) (head tail : List Stage) :
    runPlan op a b w (head ++ tail) = (runPlan op a b w head).bind (fun mid => runPlan op a b mid tail) := by
  induction head generalizing w with
  | nil => rfl
  | cons stage head ih =>
    cases left : stage.left.read a b w <;> cases right : stage.right.read a b w <;>
      simp [runPlan,left,right,ih]

theorem native_plan (l : Layout) (m : Arm64.Memory) (valid : ∀ side i, reduced (inputValue l m side i)) :
    let p := decode (readPoint m l.first)
    let q := decode (readPoint m l.second)
    let a := inputValue l m false
    let b := inputValue l m true
    ∃ mid final,
      runPlan residue a b (fun _ => none) projections = some mid ∧
      projected mid = some (projectionValues p q) ∧
      runPlan residue a b mid generic = some final ∧
      result final = some (coordinates (polynomial p q)) := by
  let p := decode (readPoint m l.first)
  let q := decode (readPoint m l.second)
  let a := inputValue l m false
  let b := inputValue l m true
  have left : fromFp2 ∘ pointInput p = a := native_inputs l m false (valid false)
  have right : fromFp2 ∘ pointInput q = b := native_inputs l m true (valid true)
  have projectedField := field_projections p q (fun _ => none)
  have outputField := field_result p q (fun _ => none)
  obtain ⟨mid,hm,observed⟩ := Option.bind_eq_some_iff.mp projectedField
  rw [runPlan_append,hm] at outputField
  obtain ⟨final,hf,written⟩ := Option.bind_eq_some_iff.mp outputField
  refine ⟨(fun i => (mid i).map fromFp2),(fun i => (final i).map fromFp2),?_,?_,?_,?_⟩
  · change runPlan residue a b (fun _ => none) projections = _
    rw [← left,← right]
    have h := runPlan_map (pointInput p) (pointInput q) (fun _ => none) projections
    rw [hm] at h
    exact h
  · rw [map_projected,observed]
    rfl
  · change runPlan residue a b (fun i => (mid i).map fromFp2) generic = _
    rw [← left,← right,runPlan_map]
    simp only [Option.bind_some] at hf
    rw [hf]
    rfl
  · rw [map_result,written]
    rfl

end Crypto.BlsG2Add
