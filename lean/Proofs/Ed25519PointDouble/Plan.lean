import Proofs.Ed25519PointDouble.Reference

namespace Crypto.Ed25519.PointDouble

open Crypto.Ed25519.PublicKey (PointWords DoublingCalls)
open Crypto.X25519.Add (FieldElement RepresentsSum)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.Reference.Curve25519Sub (RepresentsDifference)

inductive Slot
  | local (offset : Nat)
  | output (offset : Nat)
  deriving DecidableEq

def Slot.Valid : Slot → Prop
  | .local off => off % 32 = 0 ∧ off + 32 ≤ 384
  | .output off => off % 32 = 0 ∧ off + 32 ≤ 128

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
  ⟨.multiply, .local 0, .local 0, .local 128⟩,
  ⟨.multiply, .local 32, .local 32, .local 160⟩,
  ⟨.multiply, .local 64, .local 64, .local 352⟩,
  ⟨.add, .local 352, .local 352, .local 192⟩,
  ⟨.add, .local 128, .local 160, .local 224⟩,
  ⟨.add, .local 0, .local 32, .local 352⟩,
  ⟨.multiply, .local 352, .local 352, .local 256⟩,
  ⟨.sub, .local 224, .local 256, .local 352⟩,
  ⟨.sub, .local 128, .local 160, .local 288⟩,
  ⟨.add, .local 192, .local 288, .local 320⟩,
  ⟨.multiply, .local 352, .local 320, .output 0⟩,
  ⟨.multiply, .local 288, .local 224, .output 32⟩,
  ⟨.multiply, .local 352, .local 224, .output 96⟩,
  ⟨.multiply, .local 320, .local 288, .output 64⟩]

abbrev Cursor := Fin 14

def stage (i : Cursor) : Stage := stages[i.val]'(show i.val < stages.length from i.isLt)

abbrev Values := Slot → FieldElement

def captured (v : Values) : PointWords := ⟨v (.local 0), v (.local 32), v (.local 64), v (.local 96)⟩

def result (v : Values) : PointWords := ⟨v (.output 0), v (.output 32), v (.output 64), v (.output 96)⟩

theorem stage_slots (i : Cursor) :
    (stage i).left.Valid ∧ (stage i).right.Valid ∧ (stage i).dst.Valid ∧
    (stage i).dst ≠ (stage i).left ∧ (stage i).dst ≠ (stage i).right := by
  fin_cases i <;> decide +kernel

structure Advances (v : Fin 15 → Values) (i : Cursor) : Prop where
  field : (stage i).Relation (v i.castSucc (stage i).left) (v i.castSucc (stage i).right)
    (v i.succ (stage i).dst)
  frame : ∀ slot, slot.Valid → slot ≠ (stage i).dst → v i.succ slot = v i.castSucc slot

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem stages_result (v : Fin 15 → Values) (steps : ∀ i, Advances v i) :
    (result (v 14)).point = Crypto.Ed25519.PublicKey.double (captured (v 0)).point := by
  have keep (i : Cursor) (slot : Slot) (valid : slot.Valid) (ne : slot ≠ (stage i).dst) :
      v i.succ slot = v i.castSucc slot := (steps i).frame slot valid ne
  have frame (slot : Slot) (valid : slot.Valid) (lo hi : Nat) (ordered : lo ≤ hi) (within : hi ≤ 14)
      (away : ∀ i : Cursor, lo ≤ i.val → i.val < hi → slot ≠ (stage i).dst) :
      v ⟨hi, by change hi < 15; omega⟩ slot = v ⟨lo, by change lo < 15; omega⟩ slot := by
    induction hi with
    | zero =>
      apply congrArg (fun n => v n slot)
      exact Fin.ext (by change 0 = lo; omega)
    | succ hi ih =>
      by_cases eq : lo = hi + 1
      · subst lo; rfl
      · let i : Cursor := ⟨hi, by change hi < 14; omega⟩
        exact (keep i slot valid (away i (by change lo ≤ hi; omega) (by change hi < hi + 1; omega))).trans
          (ih (by omega) (by omega) (fun j lower upper => away j lower (by omega)))
  have claim (i j : Nat) (slot : Slot) (valid : slot.Valid) (ordered : i ≤ j) (within : j ≤ 14)
      (away : ((stages.drop i).take (j-i)).all (fun s => decide (slot ≠ s.dst)) = true) :
      v (Fin.ofNat 15 j) slot = v (Fin.ofNat 15 i) slot := by
    have idx (k : Nat) (hk : k < 15) : Fin.ofNat 15 k = ⟨k, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [idx j (by omega), idx i (by omega)]
    apply frame slot valid i j ordered within
    intro k low high
    have found : stages[k.val] ∈ (stages.drop i).take (j-i) := by
      apply List.mem_iff_getElem.mpr
      refine ⟨k.val-i, ?_, ?_⟩
      · rw [List.length_take, List.length_drop]
        change k.val - i < min (j - i) (14 - i)
        exact Nat.lt_min.mpr ⟨by omega, by omega⟩
      · rw [List.getElem_take, List.getElem_drop]
        congr 1
        omega
    exact of_decide_eq_true (List.all_eq_true.mp away _ found)
  have evidence : DoublingCalls (captured (v 0)) (result (v 14)) := by
    refine {
      a := v 1 (.local 128)
      b := v 2 (.local 160)
      zz := v 3 (.local 352)
      c := v 4 (.local 192)
      h := v 5 (.local 224)
      xy := v 6 (.local 352)
      xy2 := v 7 (.local 256)
      e := v 8 (.local 352)
      g := v 9 (.local 288)
      f := v 10 (.local 320)
      mulA := ?_, mulB := ?_, mulZZ := ?_, addC := ?_, addH := ?_, addXY := ?_,
      squareXY := ?_, subE := ?_, subG := ?_, addF := ?_,
      mulX := ?_, mulY := ?_, mulT := ?_, mulZ := ?_
    }
    · exact (steps 0).field
    · have h := (steps 1).field
      change RepresentsProduct (v 1 (.local 32)) (v 1 (.local 32)) (v 2 (.local 160)) at h
      rwa [show v 1 (.local 32) = v 0 (.local 32) from
          claim 0 1 (.local 32) (by decide) (by decide) (by decide) (by decide +kernel)] at h
    · have h := (steps 2).field
      change RepresentsProduct (v 2 (.local 64)) (v 2 (.local 64)) (v 3 (.local 352)) at h
      rwa [show v 2 (.local 64) = v 0 (.local 64) from
          claim 0 2 (.local 64) (by decide) (by decide) (by decide) (by decide +kernel)] at h
    · exact (steps 3).field
    · have h := (steps 4).field
      change RepresentsSum (v 4 (.local 128)) (v 4 (.local 160)) (v 5 (.local 224)) at h
      rwa [show v 4 (.local 128) = v 1 (.local 128) from
          claim 1 4 (.local 128) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 4 (.local 160) = v 2 (.local 160) from
          claim 2 4 (.local 160) (by decide) (by decide) (by decide) (by decide +kernel)] at h
    · have h := (steps 5).field
      change RepresentsSum (v 5 (.local 0)) (v 5 (.local 32)) (v 6 (.local 352)) at h
      rwa [show v 5 (.local 0) = v 0 (.local 0) from
          claim 0 5 (.local 0) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 5 (.local 32) = v 0 (.local 32) from
          claim 0 5 (.local 32) (by decide) (by decide) (by decide) (by decide +kernel)] at h
    · exact (steps 6).field
    · have h := (steps 7).field
      change RepresentsDifference (v 7 (.local 224)) (v 7 (.local 256)) (v 8 (.local 352)) at h
      rwa [show v 7 (.local 224) = v 5 (.local 224) from
          claim 5 7 (.local 224) (by decide) (by decide) (by decide) (by decide +kernel)] at h
    · have h := (steps 8).field
      change RepresentsDifference (v 8 (.local 128)) (v 8 (.local 160)) (v 9 (.local 288)) at h
      rwa [show v 8 (.local 128) = v 1 (.local 128) from
          claim 1 8 (.local 128) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 8 (.local 160) = v 2 (.local 160) from
          claim 2 8 (.local 160) (by decide) (by decide) (by decide) (by decide +kernel)] at h
    · have h := (steps 9).field
      change RepresentsSum (v 9 (.local 192)) (v 9 (.local 288)) (v 10 (.local 320)) at h
      rwa [show v 9 (.local 192) = v 4 (.local 192) from
          claim 4 9 (.local 192) (by decide) (by decide) (by decide) (by decide +kernel)] at h
    · have h := (steps 10).field
      change RepresentsProduct (v 10 (.local 352)) (v 10 (.local 320)) (v 11 (.output 0)) at h
      rwa [show v 10 (.local 352) = v 8 (.local 352) from
          claim 8 10 (.local 352) (by decide) (by decide) (by decide) (by decide +kernel),
        ← show v 14 (.output 0) = v 11 (.output 0) from
          claim 11 14 (.output 0) (by decide) (by decide) (by decide) (by decide +kernel)] at h
    · have h := (steps 11).field
      change RepresentsProduct (v 11 (.local 288)) (v 11 (.local 224)) (v 12 (.output 32)) at h
      rwa [show v 11 (.local 288) = v 9 (.local 288) from
          claim 9 11 (.local 288) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 11 (.local 224) = v 5 (.local 224) from
          claim 5 11 (.local 224) (by decide) (by decide) (by decide) (by decide +kernel),
        ← show v 14 (.output 32) = v 12 (.output 32) from
          claim 12 14 (.output 32) (by decide) (by decide) (by decide) (by decide +kernel)] at h
    · have h := (steps 12).field
      change RepresentsProduct (v 12 (.local 352)) (v 12 (.local 224)) (v 13 (.output 96)) at h
      rwa [show v 12 (.local 352) = v 8 (.local 352) from
          claim 8 12 (.local 352) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 12 (.local 224) = v 5 (.local 224) from
          claim 5 12 (.local 224) (by decide) (by decide) (by decide) (by decide +kernel),
        ← show v 14 (.output 96) = v 13 (.output 96) from
          claim 13 14 (.output 96) (by decide) (by decide) (by decide) (by decide +kernel)] at h
    · have h := (steps 13).field
      change RepresentsProduct (v 13 (.local 320)) (v 13 (.local 288)) (v 14 (.output 64)) at h
      rwa [show v 13 (.local 320) = v 10 (.local 320) from
          claim 10 13 (.local 320) (by decide) (by decide) (by decide) (by decide +kernel),
        show v 13 (.local 288) = v 9 (.local 288) from
          claim 9 13 (.local 288) (by decide) (by decide) (by decide) (by decide +kernel)] at h
  exact evidence.result

end Crypto.Ed25519.PointDouble
