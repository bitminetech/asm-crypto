import Proofs.Ed25519PointAdd.Reference
import Proofs.Ed25519PublicKey.LiteralPool

namespace Crypto.Ed25519.PointAdd

open Crypto.Ed25519.PublicKey (PointWords AdditionCalls)
open Crypto.X25519.Add (FieldElement RepresentsSum)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.Reference.Curve25519Sub (RepresentsDifference)

inductive Slot
  | local (offset : Nat)
  | output (offset : Nat)
  | coefficient
  deriving DecidableEq

def Slot.Valid : Slot → Prop
  | .local off => off % 32 = 0 ∧ off + 32 ≤ 576
  | .output off => off % 32 = 0 ∧ off + 32 ≤ 128
  | .coefficient => True

instance (s : Slot) : Decidable s.Valid := by cases s <;> unfold Slot.Valid <;> infer_instance

inductive Operation
  | multiply | add | sub
  deriving DecidableEq

structure Stage where
  operation : Operation
  left : Slot
  right : Slot
  dst : Slot
  deriving DecidableEq

def Stage.Relation (stage : Stage) (a b out : FieldElement) : Prop :=
  match stage.operation with
  | .multiply => RepresentsProduct a b out
  | .add => RepresentsSum a b out
  | .sub => RepresentsDifference a b out

def stages : List Stage := [
  ⟨.sub, .local 32, .local 0, .local 512⟩,
  ⟨.sub, .local 160, .local 128, .local 544⟩,
  ⟨.multiply, .local 512, .local 544, .local 256⟩,
  ⟨.add, .local 32, .local 0, .local 512⟩,
  ⟨.add, .local 160, .local 128, .local 544⟩,
  ⟨.multiply, .local 512, .local 544, .local 288⟩,
  ⟨.multiply, .local 96, .local 224, .local 320⟩,
  ⟨.multiply, .local 320, .coefficient, .local 544⟩,
  ⟨.multiply, .local 64, .local 192, .local 512⟩,
  ⟨.add, .local 512, .local 512, .local 352⟩,
  ⟨.sub, .local 288, .local 256, .local 384⟩,
  ⟨.sub, .local 352, .local 544, .local 416⟩,
  ⟨.add, .local 352, .local 544, .local 448⟩,
  ⟨.add, .local 288, .local 256, .local 480⟩,
  ⟨.multiply, .local 384, .local 416, .output 0⟩,
  ⟨.multiply, .local 448, .local 480, .output 32⟩,
  ⟨.multiply, .local 384, .local 480, .output 96⟩,
  ⟨.multiply, .local 416, .local 448, .output 64⟩]

abbrev Cursor := Fin 18

def stage (i : Cursor) : Stage := stages[i.val]'(show i.val < stages.length from i.isLt)

abbrev Values := Slot → FieldElement

def captured (v : Values) (off : Nat) : PointWords :=
  ⟨v (.local off), v (.local (off + 32)), v (.local (off + 64)), v (.local (off + 96))⟩

def result (v : Values) : PointWords := ⟨v (.output 0), v (.output 32), v (.output 64), v (.output 96)⟩

theorem stage_slots (i : Cursor) :
    (stage i).left.Valid ∧ (stage i).right.Valid ∧ (stage i).dst.Valid ∧
    (stage i).dst ≠ (stage i).left ∧ (stage i).dst ≠ (stage i).right := by
  fin_cases i <;> decide +kernel

theorem destination_private (i : Cursor) : (stage i).dst ≠ .coefficient := by
  fin_cases i <;> decide +kernel

structure Advances (v : Fin 19 → Values) (i : Cursor) : Prop where
  field : (stage i).Relation (v i.castSucc (stage i).left) (v i.castSucc (stage i).right)
    (v i.succ (stage i).dst)
  frame : ∀ slot, slot.Valid → slot ≠ (stage i).dst → v i.succ slot = v i.castSucc slot

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem stages_result (v : Fin 19 → Values) (steps : ∀ i, Advances v i)
    (coefficient : v 0 .coefficient = Crypto.Ed25519.PublicKey.linkedTwiceCoefficient) :
    (result (v 18)).point = Crypto.Ed25519.PublicKey.add
      (captured (v 0) 0).point (captured (v 0) 128).point := by
  have keep (i : Cursor) (slot : Slot) (valid : slot.Valid) (ne : slot ≠ (stage i).dst) :
      v i.succ slot = v i.castSucc slot := (steps i).frame slot valid ne
  have frame (slot : Slot) (valid : slot.Valid) (lo hi : Nat) (ordered : lo ≤ hi) (within : hi ≤ 18)
      (away : ∀ i : Cursor, lo ≤ i.val → i.val < hi → slot ≠ (stage i).dst) :
      v ⟨hi, by omega⟩ slot = v ⟨lo, by omega⟩ slot := by
    induction hi with
    | zero =>
      apply congrArg (fun n => v n slot)
      exact Fin.ext (by change 0 = lo; omega)
    | succ hi ih =>
      by_cases eq : lo = hi + 1
      · subst lo; rfl
      · let i : Cursor := ⟨hi, by omega⟩
        exact (keep i slot valid (away i (by change lo ≤ hi; omega) (by change hi < hi + 1; omega))).trans
          (ih (by omega) (by omega) (fun j lower upper => away j lower (by omega)))
  have claim (i j : Nat) (slot : Slot) (valid : slot.Valid) (ordered : i ≤ j) (within : j ≤ 18)
      (away : ((stages.drop i).take (j-i)).all (fun s => decide (slot ≠ s.dst)) = true) :
      v (Fin.ofNat 19 j) slot = v (Fin.ofNat 19 i) slot := by
    have idx (k : Nat) (hk : k < 19) : Fin.ofNat 19 k = ⟨k, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [idx j (by omega), idx i (by omega)]
    apply frame slot valid i j ordered within
    intro k low high
    have found : stages[k.val] ∈ (stages.drop i).take (j-i) := by
      apply List.mem_iff_getElem.mpr
      refine ⟨k.val-i, ?_, ?_⟩
      · rw [List.length_take, List.length_drop]
        change k.val - i < min (j - i) (18 - i)
        exact Nat.lt_min.mpr ⟨by omega, by omega⟩
      · rw [List.getElem_take, List.getElem_drop]
        congr 1
        omega
    exact of_decide_eq_true (List.all_eq_true.mp away _ found)
  have evidence : AdditionCalls (captured (v 0) 0) (captured (v 0) 128) (result (v 18)) := by
    refine {
      pMinus := v 1 (.local 512)
      qMinus := v 2 (.local 544)
      a := v 3 (.local 256)
      pPlus := v 4 (.local 512)
      qPlus := v 5 (.local 544)
      b := v 6 (.local 288)
      tt := v 7 (.local 320)
      c := v 8 (.local 544)
      zz := v 9 (.local 512)
      d := v 10 (.local 352)
      e := v 11 (.local 384)
      f := v 12 (.local 416)
      g := v 13 (.local 448)
      h := v 14 (.local 480)
      subP := ?_
      subQ := ?_
      mulA := ?_
      addP := ?_
      addQ := ?_
      mulB := ?_
      mulTT := ?_
      mulC := ?_
      mulZZ := ?_
      addD := ?_
      subE := ?_
      subF := ?_
      addG := ?_
      addH := ?_
      mulX := ?_
      mulY := ?_
      mulT := ?_
      mulZ := ?_
    }
    · have h := (steps 0).field
      change RepresentsDifference (v 0 (.local 32)) (v 0 (.local 0)) (v 1 (.local 512)) at h
      exact h
    · have h := (steps 1).field
      change RepresentsDifference (v 1 (.local 160)) (v 1 (.local 128)) (v 2 (.local 544)) at h
      rw [show v 1 (.local 160) = v 0 (.local 160) from claim 0 1 (.local 160) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 1 (.local 128) = v 0 (.local 128) from claim 0 1 (.local 128) (by decide) (by decide) (by decide) (by decide +kernel)] at h
      exact h
    · have h := (steps 2).field
      change RepresentsProduct (v 2 (.local 512)) (v 2 (.local 544)) (v 3 (.local 256)) at h
      rw [show v 2 (.local 512) = v 1 (.local 512) from claim 1 2 (.local 512) (by decide) (by decide) (by decide) (by decide +kernel)] at h
      exact h
    · have h := (steps 3).field
      change RepresentsSum (v 3 (.local 32)) (v 3 (.local 0)) (v 4 (.local 512)) at h
      rw [show v 3 (.local 32) = v 0 (.local 32) from claim 0 3 (.local 32) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 3 (.local 0) = v 0 (.local 0) from claim 0 3 (.local 0) (by decide) (by decide) (by decide) (by decide +kernel)] at h
      exact h
    · have h := (steps 4).field
      change RepresentsSum (v 4 (.local 160)) (v 4 (.local 128)) (v 5 (.local 544)) at h
      rw [show v 4 (.local 160) = v 0 (.local 160) from claim 0 4 (.local 160) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 4 (.local 128) = v 0 (.local 128) from claim 0 4 (.local 128) (by decide) (by decide) (by decide) (by decide +kernel)] at h
      exact h
    · have h := (steps 5).field
      change RepresentsProduct (v 5 (.local 512)) (v 5 (.local 544)) (v 6 (.local 288)) at h
      rw [show v 5 (.local 512) = v 4 (.local 512) from claim 4 5 (.local 512) (by decide) (by decide) (by decide) (by decide +kernel)] at h
      exact h
    · have h := (steps 6).field
      change RepresentsProduct (v 6 (.local 96)) (v 6 (.local 224)) (v 7 (.local 320)) at h
      rw [show v 6 (.local 96) = v 0 (.local 96) from claim 0 6 (.local 96) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 6 (.local 224) = v 0 (.local 224) from claim 0 6 (.local 224) (by decide) (by decide) (by decide) (by decide +kernel)] at h
      exact h
    · have h := (steps 7).field
      change RepresentsProduct (v 7 (.local 320)) (v 7 (.coefficient)) (v 8 (.local 544)) at h
      rw [show v 7 (.coefficient) = v 0 (.coefficient) from claim 0 7 (.coefficient) (by decide) (by decide) (by decide) (by decide +kernel),
        coefficient,
        Crypto.Ed25519.PublicKey.linkedTwiceCoefficient_correct] at h
      exact h
    · have h := (steps 8).field
      change RepresentsProduct (v 8 (.local 64)) (v 8 (.local 192)) (v 9 (.local 512)) at h
      rw [show v 8 (.local 64) = v 0 (.local 64) from claim 0 8 (.local 64) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 8 (.local 192) = v 0 (.local 192) from claim 0 8 (.local 192) (by decide) (by decide) (by decide) (by decide +kernel)] at h
      exact h
    · have h := (steps 9).field
      change RepresentsSum (v 9 (.local 512)) (v 9 (.local 512)) (v 10 (.local 352)) at h
      exact h
    · have h := (steps 10).field
      change RepresentsDifference (v 10 (.local 288)) (v 10 (.local 256)) (v 11 (.local 384)) at h
      rw [show v 10 (.local 288) = v 6 (.local 288) from claim 6 10 (.local 288) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 10 (.local 256) = v 3 (.local 256) from claim 3 10 (.local 256) (by decide) (by decide) (by decide) (by decide +kernel)] at h
      exact h
    · have h := (steps 11).field
      change RepresentsDifference (v 11 (.local 352)) (v 11 (.local 544)) (v 12 (.local 416)) at h
      rw [show v 11 (.local 352) = v 10 (.local 352) from claim 10 11 (.local 352) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 11 (.local 544) = v 8 (.local 544) from claim 8 11 (.local 544) (by decide) (by decide) (by decide) (by decide +kernel)] at h
      exact h
    · have h := (steps 12).field
      change RepresentsSum (v 12 (.local 352)) (v 12 (.local 544)) (v 13 (.local 448)) at h
      rw [show v 12 (.local 352) = v 10 (.local 352) from claim 10 12 (.local 352) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 12 (.local 544) = v 8 (.local 544) from claim 8 12 (.local 544) (by decide) (by decide) (by decide) (by decide +kernel)] at h
      exact h
    · have h := (steps 13).field
      change RepresentsSum (v 13 (.local 288)) (v 13 (.local 256)) (v 14 (.local 480)) at h
      rw [show v 13 (.local 288) = v 6 (.local 288) from claim 6 13 (.local 288) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 13 (.local 256) = v 3 (.local 256) from claim 3 13 (.local 256) (by decide) (by decide) (by decide) (by decide +kernel)] at h
      exact h
    · have h := (steps 14).field
      change RepresentsProduct (v 14 (.local 384)) (v 14 (.local 416)) (v 15 (.output 0)) at h
      rw [show v 14 (.local 384) = v 11 (.local 384) from claim 11 14 (.local 384) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 14 (.local 416) = v 12 (.local 416) from claim 12 14 (.local 416) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 15 (.output 0) = v 18 (.output 0) from (claim 15 18 (.output 0) (by decide) (by decide) (by decide) (by decide +kernel)).symm] at h
      exact h
    · have h := (steps 15).field
      change RepresentsProduct (v 15 (.local 448)) (v 15 (.local 480)) (v 16 (.output 32)) at h
      rw [show v 15 (.local 448) = v 13 (.local 448) from claim 13 15 (.local 448) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 15 (.local 480) = v 14 (.local 480) from claim 14 15 (.local 480) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 16 (.output 32) = v 18 (.output 32) from (claim 16 18 (.output 32) (by decide) (by decide) (by decide) (by decide +kernel)).symm] at h
      exact h
    · have h := (steps 16).field
      change RepresentsProduct (v 16 (.local 384)) (v 16 (.local 480)) (v 17 (.output 96)) at h
      rw [show v 16 (.local 384) = v 11 (.local 384) from claim 11 16 (.local 384) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 16 (.local 480) = v 14 (.local 480) from claim 14 16 (.local 480) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 17 (.output 96) = v 18 (.output 96) from (claim 17 18 (.output 96) (by decide) (by decide) (by decide) (by decide +kernel)).symm] at h
      exact h
    · have h := (steps 17).field
      change RepresentsProduct (v 17 (.local 416)) (v 17 (.local 448)) (v 18 (.output 64)) at h
      rw [show v 17 (.local 416) = v 12 (.local 416) from claim 12 17 (.local 416) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 17 (.local 448) = v 13 (.local 448) from claim 13 17 (.local 448) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 18 (.output 64) = v 18 (.output 64) from (claim 18 18 (.output 64) (by decide) (by decide) (by decide) (by decide +kernel)).symm] at h
      exact h
  exact evidence.result

end Crypto.Ed25519.PointAdd
