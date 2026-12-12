import Proofs.Ed25519PointMul.RISCV64PairedRound

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

structure PairedFinish {base : Addr} (c : Call base) (s t : CPU) : Prop where
  cursor : LoopBoundary c t 0
  value : Result (scalarAt c.start (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
    (pointAt t (accumulatorRegion c.cpu).base) c.inputValid
  frame : ∀ p, ¬(roundScratch c.cpu).Contains p → t.mem.cells p = s.mem.cells p
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r

private theorem advancePrefix {base : Addr} {c : Call base} {s t : CPU} {prior : List (List Access)} {n : Nat}
    (fits : n < 256) (path : Trace base c.cpu c.start prior s)
    (snapshot : pointAt s (snapshotRegion c.cpu).base = pointAt c.cpu (inputRegion c.cpu).base)
    (refinement : Prefix (scalarAt c.start (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt s (accumulatorRegion c.cpu).base) c.inputValid (256 - (n + 1)))
    (round : RoundValue c s t ⟨n, fits⟩) :
    Prefix (scalarAt c.start (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt t (accumulatorRegion c.cpu).base) c.inputValid (256 - n) := by
  obtain ⟨doubled, added, mathD, mathA, value⟩ := round
  rw [snapshot] at mathA
  rw [scalarPreserved c (.nil _) path] at value
  have next := prefix_next (show 256 - (n+1) < 256 by omega) refinement mathD mathA
  have index : 255 - (256 - (n+1)) = n := by omega
  have processed : 256 - (n+1) + 1 = 256 - n := by omega
  change pointAt t (accumulatorRegion c.cpu).base =
    (if ScalarBit (scalarAt c.start (scalarRegion c.cpu).base) n then added else doubled) at value
  rwa [index, processed, ← value] at next

theorem pairedValueLoop {base : Addr} {c d : Call base} (same : SamePublic c d)
    (remaining : Nat) (bound : remaining ≤ 256) {s t : CPU} {prior : List (List Access)}
    (left : Trace base c.cpu c.start prior s) (right : Trace base d.cpu d.start prior t)
    (a : LoopBoundary c s remaining) (b : LoopBoundary d t remaining)
    (snapshotA : pointAt s (snapshotRegion c.cpu).base = pointAt c.cpu (inputRegion c.cpu).base)
    (snapshotB : pointAt t (snapshotRegion d.cpu).base = pointAt d.cpu (inputRegion d.cpu).base)
    (goodA : Prefix (scalarAt c.start (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt s (accumulatorRegion c.cpu).base) c.inputValid (256 - remaining))
    (goodB : Prefix (scalarAt d.start (scalarRegion d.cpu).base) (pointAt d.cpu (inputRegion d.cpu).base)
      (pointAt t (accumulatorRegion d.cpu).base) d.inputValid (256 - remaining)) :
    ∃ u v events, Trace base c.cpu s events u ∧ Trace base d.cpu t events v ∧
      events.length ≤ 5276 * remaining ∧ PairedFinish c s u ∧ PairedFinish d t v := by
  induction remaining generalizing s t prior with
  | zero =>
    exact ⟨s, t, [], .nil _, .nil _, by simp,
      ⟨a, prefix_complete goodA, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨b, prefix_complete goodB, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | succ n ih =>
    let i : Fin 256 := ⟨n, by omega⟩
    obtain ⟨x, y, events, pathA, pathB, nextA, nextB, _, _, count, valueA, valueB⟩ :=
      roundPair same left right i (roundReady i.isLt a) (roundReady i.isLt b)
        goodA.1 goodB.1 (snapshotA.symm ▸ c.inputValid) (snapshotB.symm ▸ d.inputValid)
    have copiedA := (roundKeepsSnapshot c nextA.frame).trans snapshotA
    have copiedB := (roundKeepsSnapshot d nextB.frame).trans snapshotB
    obtain ⟨u, v, rest, tailA, tailB, tailCount, exitA, exitB⟩ :=
      ih (by omega) (left.append pathA) (right.append pathB)
        (roundFinish i.isLt nextA) (roundFinish i.isLt nextB) copiedA copiedB
        (advancePrefix i.isLt left snapshotA goodA valueA) (advancePrefix i.isLt right snapshotB goodB valueB)
    refine ⟨u, v, events ++ rest, pathA.append tailA, pathB.append tailB, ?_,
      ⟨exitA.cursor, exitA.value, fun p h => (exitA.frame p h).trans (nextA.frame p h),
        fun r h => (exitA.platform r h).trans (nextA.platform r h)⟩,
      ⟨exitB.cursor, exitB.value, fun p h => (exitB.frame p h).trans (nextB.frame p h),
        fun r h => (exitB.platform r h).trans (nextB.platform r h)⟩⟩
    rw [List.length_append, Nat.mul_succ]
    omega

private theorem startPrefix {base : Addr} (c : Call base) (first : StartResult c) :
    Prefix (scalarAt c.start (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt (pointMulEntry c.start) (accumulatorRegion c.cpu).base) c.inputValid 0 :=
  prefix_initial c.inputValid (first.neutral.symm ▸ neutralValid) (first.neutral.symm ▸ neutralAffine)

private theorem completed {base : Addr} (c : Call base) (first : StartResult c) {s : CPU}
    (finish : PairedFinish c (pointMulEntry c.start) s) : MachineResult c (returned (copied s)) := by
  have cursor := finish.cursor
  have post := returnEffect c cursor (finishSaved c cursor first.saved finish.frame)
  have value := finish.value
  have word : pointAt (returned (copied s)) (outputRegion c.cpu).base =
      pointAt s (accumulatorRegion c.cpu).base := by
    unfold pointAt
    rw [post.memory]
    exact copiedValue c cursor
  rw [scalarAtStart c, ← word] at value
  refine ⟨value, post.pc, post.stack, post.status, post.saved, fun r h => ?_⟩
  refine (post.platform r h).trans (Eq.trans ?_ ((finish.platform r h).trans (first.platform r h)))
  rcases h with rfl | rfl
  all_goals exact Crypto.Poly1305.RISCV64.execute_keeps_register outputCode s _ (by decide +kernel)

theorem serialPairedResult {base : Addr} {c d : Call base} (same : SamePublic c d) :
    ∃ u v events, Trace base c.cpu c.start events u ∧ Trace base d.cpu d.start events v ∧
      events.length ≤ instructionBound ∧ MachineResult c u ∧ MachineResult d v := by
  have l := startReplay c
  have r := startReplay d
  have equal := entryPublic same
  have startR := equal.symm ▸ r.path
  obtain ⟨u, v, middle, pathL, pathR, count, finishL, finishR⟩ :=
    pairedValueLoop same 256 (by decide) l.path startR l.cursor r.cursor l.snapshot r.snapshot
      (startPrefix c l) (startPrefix d r)
  have runsL := l.path.append pathL
  have runsR := startR.append pathR
  have outputL := copyReplay c runsL finishL.cursor
  have outputR := copyReplay d runsR finishR.cursor
  have returnL := returnReplay c runsL finishL.cursor
  have returnR := returnReplay d runsR finishR.cursor
  have common := exitPublic same finishL.cursor finishR.cursor
  exact ⟨_, _, _, runsL.append (outputL.append returnL),
    runsR.append ((common.1.symm ▸ outputR).append (common.2.symm ▸ returnR)),
    by
      simp only [List.length_append, l.count, observePolyCode_length]
      change 69 + middle.length + (33 + 15) ≤ instructionBound
      unfold instructionBound
      omega, completed c l finishL, completed d r finishR⟩

theorem serialPaired {base : Addr} {c d : Call base} (same : SamePublic c d) :
    ∃ u v events, Trace base c.cpu c.start events u ∧ Trace base d.cpu d.start events v := by
  obtain ⟨u, v, events, left, right, _, _, _⟩ := serialPairedResult same
  exact ⟨u, v, events, left, right⟩

theorem actualPaired {base : Addr} {c d : Call base} (same : SamePublic c d)
    (ec : c.Environment) (ed : d.Environment) :
    ∃ u v events, Scheduled c ec events u ∧ Scheduled d ed events v := by
  obtain ⟨_, _, events, left, right⟩ := serialPaired same
  obtain ⟨_, left, _, _⟩ := c.restore left
  obtain ⟨_, right, _, _⟩ := d.restore right
  obtain ⟨m, u, lu, gu, _, su⟩ := left.schedule ec.schedule 0 c.cpu (BorrowAgreement.refl _ _) ec.machine ec.board ec.initial
  obtain ⟨n, v, lv, gv, _, sv⟩ := right.schedule ed.schedule 0 d.cpu (BorrowAgreement.refl _ _) ed.machine ed.board ed.initial
  exact ⟨u, v, events, ⟨m, lu, gu, su⟩, ⟨n, lv, gv, sv⟩⟩

#print axioms actualPaired

end Crypto.Ed25519.PointMul.RISCV64
