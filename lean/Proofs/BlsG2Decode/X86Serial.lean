import Proofs.BlsG2Decode.X86Predicate

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.BlsG2Uncompress.X86_64 (outputCopy)
open Crypto.BlsG2InSubgroup (test)
open Crypto.BlsG2Double (decode)

def instructionBound (adx : Bool) : Nat :=
  BlsG2Uncompress.X86_64.instructionBound adx + predicateBound adx + 173

private theorem observations_length (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp [observations, ih]

private theorem finish_length (ok : Bool) (s : Cpu) :
    (observations (ReturnLane ok) s).length = 9 := by
  rw [observations_length]
  cases ok <;> rfl

private theorem commit_length (s : Cpu) : (observations outputCopy s).length = 146 := by
  rw [observations_length]
  rfl

structure Joined (adx : Bool) (base : Val) (rights : Authority) (s : Cpu) (es : List Event) (t : Cpu) : Prop where
  walk : Walk adx base rights (scope adx base s) s es t
  shared : ∀ p, (scope adx base s).shared p → t.mem.read p = s.mem.read p

theorem Joined.append {adx base rights s es t fs u} (h : Joined adx base rights s es t)
    (b : Boundary adx base rights s) (next : LinkedReplay (wrapperFamily adx base) rights t fs u) :
    Joined adx base rights s (es ++ fs) u :=
  ⟨h.walk.append (b.walk next), fun p held =>
    (next.keeps_unwritable p (b.readonly p held)).trans (h.shared p held)⟩

private theorem same_finish {adx base ra rb a b x y es} (ok : Bool)
    (left : ResourcesAt adx base ra a) (right : ResourcesAt adx base rb b)
    (same : SamePublic a b) (ha : Ready base ok a x) (hb : Ready base ok b y)
    (pathA : Joined adx base ra a es x)
    (pathB : Joined adx base rb b es y) :
    ∃ ea outA outB, ea.length = es.length + 9 ∧
      Joined adx base ra a ea outA ∧ Joined adx base rb b ea outB ∧
      Result a outA ∧ Result b outB := by
  obtain ⟨doneA, resA⟩ := finish_caller left.boundary.wrapper left.boundary.output
    (left.boundary.loaded pathA.shared) pathA.walk.platform ok ha
  obtain ⟨doneB, resB⟩ := finish_caller right.boundary.wrapper right.boundary.output
    (right.boundary.loaded pathB.shared) pathB.walk.platform ok hb
  have sameEvents := finish_public ok (ha.pc.trans hb.pc.symm) (by rw [ha.stack,hb.stack,same.stack]) ha.live hb.live
  rw [← sameEvents] at doneB
  exact ⟨_, _, _, by simp only [List.length_append, finish_length],
    pathA.append left.boundary doneA, pathB.append right.boundary doneB, resA, resB⟩

theorem paired_serial {adx base ra rb a b}
    (left : ResourcesAt adx base ra a) (right : ResourcesAt adx base rb b) (same : SamePublic a b) :
    ∃ es x y, Joined adx base ra a es x ∧ Joined adx base rb b es y ∧
      es.length ≤ instructionBound adx ∧ Result a x ∧ Result b y := by
  obtain ⟨es, x, y, pa, pb, count⟩ := paired_parser left.boundary right.boundary left.parser right.parser same
  cases ref : BlsG2Uncompress.reference (callerEncoded a) with
  | none =>
    have refB := same.bytes ▸ ref
    have ha : Ready base false a x :=
      ⟨by simpa [ref, returnOffset] using pa.pc, pa.live, pa.stack, pa.slots,
        by rw [native_reference, ref]; exact ⟨rfl, pa.output⟩⟩
    have hb : Ready base false b y :=
      ⟨by simpa [refB, returnOffset] using pb.pc, pb.live, pb.stack, pb.slots,
        by rw [native_reference, refB]; exact ⟨rfl, pb.output⟩⟩
    obtain ⟨final, outA, outB, len, runA, runB, valueA, valueB⟩ :=
      same_finish false left right same ha hb ⟨pa.run, pa.shared⟩ ⟨pb.run, pb.shared⟩
    exact ⟨final, outA, outB, runA, runB, by unfold instructionBound; omega, valueA, valueB⟩
  | some point =>
    obtain ⟨middle, u, v, subA, subB, len⟩ := pair_predicate left right same pa pb ref
    have full : reference (callerEncoded a) = if test (decode point) then some point else none := by
      rw [native_reference, ref, Option.filter_some]
    by_cases ok : test (decode point) = true
    · have resultA : reference (callerEncoded a) = some point := by simpa [ok] using full
      have resultB := same.bytes ▸ resultA
      have pcA : u.rip = base + 73#64 := by simpa [ok] using subA.pc
      have pcB : v.rip = base + 73#64 := by simpa [ok] using subB.pc
      obtain ⟨copyA, ha⟩ := copy_ready left.boundary.wrapper left.boundary.output
        (left.boundary.loaded subA.shared) resultA pcA subA.live subA.stack subA.dst subA.slots subA.point
      obtain ⟨copyB, hb⟩ := copy_ready right.boundary.wrapper right.boundary.output
        (right.boundary.loaded subB.shared) resultB pcB subB.live subB.stack subB.dst subB.slots subB.point
      have seen := copy_public (pcA.trans pcB.symm) (by rw [subA.stack,subB.stack,same.stack])
        (by rw [subA.dst,subB.dst,same.output]) subA.live subB.live
      rw [← seen] at copyB
      obtain ⟨final, outA, outB, size, runA, runB, valueA, valueB⟩ :=
        same_finish true left right same ha hb
          (Joined.append ⟨subA.run, subA.shared⟩ left.boundary copyA)
          (Joined.append ⟨subB.run, subB.shared⟩ right.boundary copyB)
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
        same_finish false left right same ha hb ⟨subA.run, subA.shared⟩ ⟨subB.run, subB.shared⟩
      exact ⟨final, outA, outB, runA, runB, by unfold instructionBound; omega, valueA, valueB⟩

#print axioms Joined.append
#print axioms paired_serial

end Crypto.BlsG2Decode.X86_64
