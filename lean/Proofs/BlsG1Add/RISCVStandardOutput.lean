import Proofs.BlsG1Add.RISCVStandardSelectDone
import Proofs.BlsG1Double.Output

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsG1Double (pointRegion pointValue coordinates readPoint decode point_value decode_coordinates)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open EthLib.Cryptography.Bls (G1 Fp)

private theorem observed_some {α : Type} {work : Fin 15 → Option α} {a b c d x y z : α}
    (known : observed work = some (a,b,c,d,x,y,z)) :
    work 2 = some a ∧ work 3 = some b ∧ work 4 = some c ∧ work 5 = some d ∧
      work 12 = some x ∧ work 13 = some y ∧ work 14 = some z := by
  unfold observed at known
  cases h₂ : work 2 with
  | none => simp [h₂] at known
  | some v₂ =>
    cases h₃ : work 3 with
    | none => simp [h₂,h₃] at known
    | some v₃ =>
      cases h₄ : work 4 with
      | none => simp [h₂,h₃,h₄] at known
      | some v₄ =>
        cases h₅ : work 5 with
        | none => simp [h₂,h₃,h₄,h₅] at known
        | some v₅ =>
          cases h₁₂ : work 12 with
          | none => simp [h₂,h₃,h₄,h₅,h₁₂] at known
          | some v₁₂ =>
            cases h₁₃ : work 13 with
            | none => simp [h₂,h₃,h₄,h₅,h₁₂,h₁₃] at known
            | some v₁₃ =>
              cases h₁₄ : work 14 with
              | none => simp [h₂,h₃,h₄,h₅,h₁₂,h₁₃,h₁₄] at known
              | some v₁₄ =>
                simpa [h₂,h₃,h₄,h₅,h₁₂,h₁₃,h₁₄] using known

private def rawCoordinates (p : BlsG1Neg.Point) :=
  (EthLib.Base.ByteOrder.ofLE p.x, EthLib.Base.ByteOrder.ofLE p.y, EthLib.Base.ByteOrder.ofLE p.z)

theorem selector_value {base : Addr} (c : Invocation base) {s t : CPU} (front : Front c s)
    (ready : Ready c s (readyLoop s)) (out : SelectorResult c s t) :
    pointValue t.mem ((layout c.cpu).work+576#64) = reference (firstPoint c.cpu) (secondPoint c.cpu) := by
  let u := readyLoop s
  let l := layout c.cpu
  let p := decode (firstPoint c.cpu)
  let q := decode (secondPoint c.cpu)
  have pv := source_canonical l c.cpu.mem false (c.canonical false)
  have qv := source_canonical l c.cpu.mem true (c.canonical true)
  obtain ⟨values, measured, known⟩ := front.work
  have observed := observed_some measured
  have baseSlice : slice (workRegion l) 0 144 = pointRegion l.work := by
    simp [slice,workRegion,pointRegion]
  have same (off : Nat) (later : 144 ≤ off) (fits : off+144 ≤ 720) :
      pointValue u.mem (l.work+BitVec.ofNat 64 off) = pointValue s.mem (l.work+BitVec.ofNat 64 off) := by
    have good := (layout_valid c).work
    apply point_agrees _ _ _ (slice_valid _ off 144 good (by exact fits) (by decide))
    intro x hit
    apply ready.frame
    intro h
    rw [← baseSlice] at h
    exact slices_disjoint _ 0 144 off 144 good later fits (by decide) (by decide) x ⟨h,hit⟩
  have original (side : Bool) :
      pointValue u.mem (source l side) = pointValue s.mem (source l side) := by
    apply point_agrees _ _ _ (c.sourceValid side)
    intro x h
    apply ready.frame
    intro work
    have hit : (slice (workRegion l) 0 144).Contains x := baseSlice.symm ▸ work
    exact c.stackSource side x ⟨work_inside c x (slice_inside _ _ _ (layout_valid c).work
      (by change 144 ≤ 720; decide) (by decide) x hit),h⟩
  have left : pointValue u.mem (Candidate.first.address u) = coordinates p := by
    change pointValue u.mem (u.reg 10#5) = _
    rw [ready.first]
    exact (original false).trans ((point_value _ _).trans
      ((congrArg rawCoordinates front.first).trans (decode_coordinates _ pv).symm))
  have right : pointValue u.mem (Candidate.second.address u) = coordinates q := by
    change pointValue u.mem (u.reg 11#5) = _
    rw [ready.second]
    exact (original true).trans ((point_value _ _).trans
      ((congrArg rawCoordinates front.second).trans (decode_coordinates _ qv).symm))
  have generic : pointValue u.mem (Candidate.general.address u) = coordinates (polynomial p q) := by
    change pointValue u.mem (u.reg 29#5+576#64) = _
    rw [ready.work]
    apply (same 576 (by decide) (by decide)).trans
    change pointValue s.mem (l.work+576#64) = _
    unfold pointValue
    have y : l.work+576#64+48#64 = l.work+624#64 := by rw [BitVec.add_assoc]; rfl
    have z : l.work+576#64+96#64 = l.work+672#64 := by rw [BitVec.add_assoc]; rfl
    rw [y,z]
    exact Prod.ext (known 12 _ observed.2.2.2.2.1 (by decide))
      (Prod.ext (known 13 _ observed.2.2.2.2.2.1 (by decide)) (known 14 _ observed.2.2.2.2.2.2 (by decide)))
  have dbl : pointValue u.mem (Candidate.doubled.address u) = coordinates p.double := by
    change pointValue u.mem (u.reg 29#5+288#64) = _
    rw [ready.work]
    exact (same 288 (by decide) (by decide)).trans front.doubled
  have zero : pointValue u.mem (Candidate.infinity.address u) = coordinates (G1.zero : G1 Fp) := by
    change pointValue u.mem (u.reg 29#5) = _
    rw [ready.work]; exact ready.infinity
  have fi : Probe.firstZero.answer s = (fromFp p.z == 0) := by
    have keep : pointValue s.mem l.first = coordinates p :=
      (point_value _ _).trans ((congrArg rawCoordinates front.first).trans (decode_coordinates _ pv).symm)
    change (fieldValue s.mem (s.reg 10#5+96#64) == 0) = _
    rw [front.ready.first]
    exact congrArg (· == 0) (congrArg (fun x : Nat × Nat × Nat => x.2.2) keep)
  have si : Probe.secondZero.answer s = (fromFp q.z == 0) := by
    have keep : pointValue s.mem l.second = coordinates q :=
      (point_value _ _).trans ((congrArg rawCoordinates front.second).trans (decode_coordinates _ qv).symm)
    change (fieldValue s.mem (s.reg 11#5+96#64) == 0) = _
    rw [front.ready.second]
    exact congrArg (· == 0) (congrArg (fun x : Nat × Nat × Nat => x.2.2) keep)
  have su : Probe.sameU.answer s = (fromFp (project p q).u1 == fromFp (project p q).u2) := by
    change (fieldValue s.mem (s.reg 13#5+96#64) == fieldValue s.mem (s.reg 13#5+144#64)) = _
    rw [front.ready.work]
    exact congrArg₂ (fun x y : Nat => x == y) (known 2 _ observed.1 (by decide))
      (known 3 _ observed.2.1 (by decide))
  have sv : Probe.sameS.answer s = (fromFp (project p q).s1 == fromFp (project p q).s2) := by
    change (fieldValue s.mem (s.reg 13#5+192#64) == fieldValue s.mem (s.reg 13#5+240#64)) = _
    rw [front.ready.work]
    exact congrArg₂ (fun x y : Nat => x == y) (known 4 _ observed.2.2.1 (by decide))
      (known 5 _ observed.2.2.2.1 (by decide))
  rw [out.memory, reference, select_matches_reference]
  change pointValue (selectionMemory u _ 18) (l.work+576#64) = _
  rw [← ready.output]
  have result (k : Candidate) :
      pointValue (selectionMemory u k 18) (u.reg 12#5) = pointValue u.mem (k.address u) :=
    BlsG1Double.chosen_point u.mem (u.reg 12#5) (k.address u) 0#64 true
  rw [result]
  unfold choice
  rw [map_select (fun k : Candidate => pointValue u.mem (k.address u))]
  rw [left,right,generic,dbl,zero,fi,si,su,sv]

end Crypto.BlsG1Add.Standard.RISCV64
