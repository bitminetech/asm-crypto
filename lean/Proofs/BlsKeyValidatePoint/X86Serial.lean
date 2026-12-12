import Proofs.BlsKeyValidatePoint.X86Predicate

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded outputCopy)
open Crypto.BlsG1Double (decode)

def instructionBound (adx : Bool) : Nat :=
  BlsG1Uncompress.X86_64.instructionBound + BlsG1InSubgroup.X86_64.instructionBound adx + 117

private theorem observations_length (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp [observations, ih]

private theorem finish_length (ok : Bool) (s : Cpu) :
    (observations (ReturnLane ok) s).length = 9 := by
  rw [observations_length]
  cases ok <;> rfl

private theorem commit_length (s : Cpu) : (observations outputCopy s).length = 74 := by
  rw [observations_length]
  rfl

private theorem same_finish {adx base ra rb a b x y es} (ok : Bool)
    (left : Resources adx base ra a) (right : Resources adx base rb b)
    (same : SamePublic a b) (ha : Ready base ok a x) (hb : Ready base ok b y)
    (pathA : LinkedReplay (family adx base) ra a es x)
    (pathB : LinkedReplay (family adx base) rb b es y) :
    ∃ ea outA outB, ea.length = es.length + 9 ∧
      LinkedReplay (family adx base) ra a ea outA ∧ LinkedReplay (family adx base) rb b ea outB ∧
      Result a outA ∧ Result b outB := by
  obtain ⟨doneA, resA⟩ := finish_caller left pathA ok ha
  obtain ⟨doneB, resB⟩ := finish_caller right pathB ok hb
  have sameEvents := finish_public ok (ha.pc.trans hb.pc.symm) (by rw [ha.stack,hb.stack,same.stack]) ha.live hb.live
  rw [← sameEvents] at doneB
  exact ⟨_, _, _, by simp only [List.length_append, finish_length], doneA, doneB, resA, resB⟩

theorem paired_serial {adx base ra rb a b}
    (left : Resources adx base ra a) (right : Resources adx base rb b) (same : SamePublic a b) :
    ∃ es x y, LinkedReplay (family adx base) ra a es x ∧ LinkedReplay (family adx base) rb b es y ∧
      es.length ≤ instructionBound adx ∧ Result a x ∧ Result b y := by
  obtain ⟨es, x, y, pa, pb, count⟩ := paired_parser left right same
  cases ref : BlsG1Uncompress.reference (callerEncoded a) with
  | none =>
    have refB := same.bytes ▸ ref
    have ha : Ready base false a x :=
      ⟨by simpa [ref, returnOffset] using pa.pc, pa.live, pa.stack, pa.slots,
        by rw [reference_compose, ref]; exact ⟨rfl, pa.output⟩⟩
    have hb : Ready base false b y :=
      ⟨by simpa [refB, returnOffset] using pb.pc, pb.live, pb.stack, pb.slots,
        by rw [reference_compose, refB]; exact ⟨rfl, pb.output⟩⟩
    obtain ⟨final, outA, outB, len, runA, runB, valueA, valueB⟩ :=
      same_finish false left right same ha hb pa.run pb.run
    exact ⟨final, outA, outB, runA, runB, by unfold instructionBound; omega, valueA, valueB⟩
  | some point =>
    obtain ⟨checkedEvents, u, v, gateA, gateB, gateLen⟩ := pair_check left right same pa pb ref
    by_cases finitePoint : finite point = true
    · obtain ⟨middle, u, v, subA, subB, len⟩ := pair_predicate left right same gateA gateB ref finitePoint
      have full : reference (callerEncoded a) = if (decode point).inSubgroup then some point else none := by
        simp [reference_compose, ref, Option.filter, finitePoint, BlsG1InSubgroup.reference]
      by_cases ok : (decode point).inSubgroup = true
      · have resultA : reference (callerEncoded a) = some point := by simpa [ok] using full
        have resultB := same.bytes ▸ resultA
        have pcA : u.rip = base + 131#64 := by simpa [ok] using subA.pc
        have pcB : v.rip = base + 131#64 := by simpa [ok] using subB.pc
        obtain ⟨copyA, ha⟩ := copy_ready left subA.run resultA pcA subA.live subA.stack subA.dst subA.slots subA.point
        obtain ⟨copyB, hb⟩ := copy_ready right subB.run resultB pcB subB.live subB.stack subB.dst subB.slots subB.point
        have seen := copy_public (pcA.trans pcB.symm) (by rw [subA.stack,subB.stack,same.stack])
          (by rw [subA.dst,subB.dst,same.output]) subA.live subB.live
        rw [← seen] at copyB
        obtain ⟨final, outA, outB, size, runA, runB, valueA, valueB⟩ :=
          same_finish true left right same ha hb copyA copyB
        simp only [List.length_append, commit_length] at size
        exact ⟨final, outA, outB, runA, runB, by unfold instructionBound; omega, valueA, valueB⟩
      · have resultA : reference (callerEncoded a) = none := by simpa [ok] using full
        have resultB := same.bytes ▸ resultA
        have ha : Ready base false a u :=
          ⟨by simpa [ok, returnOffset] using subA.pc, subA.live, subA.stack, subA.slots,
            by rw [resultA]; exact ⟨rfl, subA.output⟩⟩
        have hb : Ready base false b v :=
          ⟨by simpa [ok, returnOffset] using subB.pc, subB.live, subB.stack, subB.slots,
            by rw [resultB]; exact ⟨rfl, subB.output⟩⟩
        obtain ⟨final, outA, outB, size, runA, runB, valueA, valueB⟩ :=
          same_finish false left right same ha hb subA.run subB.run
        exact ⟨final, outA, outB, runA, runB, by unfold instructionBound; omega, valueA, valueB⟩

    · have resultA : reference (callerEncoded a) = none := by
        simp [reference_compose, ref, Option.filter, finitePoint, BlsG1InSubgroup.reference]
      have resultB := same.bytes ▸ resultA
      have ha : Ready base false a u :=
        ⟨by simpa [finitePoint, returnOffset] using gateA.pc,
          gateA.live, gateA.stack, gateA.slots, by rw [resultA]; exact ⟨rfl, gateA.output⟩⟩
      have hb : Ready base false b v :=
        ⟨by simpa [finitePoint, returnOffset] using gateB.pc,
          gateB.live, gateB.stack, gateB.slots, by rw [resultB]; exact ⟨rfl, gateB.output⟩⟩
      obtain ⟨final, outA, outB, size, runA, runB, valueA, valueB⟩ :=
        same_finish false left right same ha hb gateA.run gateB.run
      exact ⟨final, outA, outB, runA, runB, by unfold instructionBound; omega, valueA, valueB⟩

#print axioms paired_serial

end Crypto.BlsKeyValidatePoint.X86_64
