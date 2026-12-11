import Proofs.Ed25519PointMul.RISCV64PairedRound

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem pairedLoop {base : Addr} {c d : Call base} (same : SamePublic c d)
    (remaining : Nat) (bound : remaining ≤ 256) {s t : CPU} {prior : List (List Access)}
    (left : Trace base c.cpu c.start prior s) (right : Trace base d.cpu d.start prior t)
    (a : LoopBoundary c s remaining) (b : LoopBoundary d t remaining)
    (goodA : WellFormed (pointAt s (accumulatorRegion c.cpu).base))
    (goodB : WellFormed (pointAt t (accumulatorRegion d.cpu).base))
    (pointA : WellFormed (pointAt s (snapshotRegion c.cpu).base))
    (pointB : WellFormed (pointAt t (snapshotRegion d.cpu).base)) :
    ∃ u v events, Trace base c.cpu s events u ∧ Trace base d.cpu t events v ∧
      LoopBoundary c u 0 ∧ LoopBoundary d v 0 := by
  induction remaining generalizing s t prior with
  | zero => exact ⟨s, t, [], .nil _, .nil _, a, b⟩
  | succ n ih =>
    let i : Fin 256 := ⟨n, by omega⟩
    obtain ⟨x, y, events, pathA, pathB, nextA, nextB, validA, validB⟩ :=
      roundPair same left right i (roundReady i.isLt a) (roundReady i.isLt b) goodA goodB pointA pointB
    have snapshotA := roundKeepsSnapshot c nextA.frame
    have snapshotB := roundKeepsSnapshot d nextB.frame
    obtain ⟨u, v, rest, tailA, tailB, exitA, exitB⟩ := ih (by omega) (left.append pathA) (right.append pathB)
      (roundFinish i.isLt nextA) (roundFinish i.isLt nextB) validA validB
      (snapshotA.symm ▸ pointA) (snapshotB.symm ▸ pointB)
    exact ⟨u, v, events ++ rest, pathA.append tailA, pathB.append tailB, exitA, exitB⟩

theorem serialPaired {base : Addr} {c d : Call base} (same : SamePublic c d) :
    ∃ u v events, Trace base c.cpu c.start events u ∧ Trace base d.cpu d.start events v := by
  have l := startReplay c
  have r := startReplay d
  have equal := entryPublic same
  have startR := equal.symm ▸ r.path
  obtain ⟨u, v, middle, pathL, pathR, finishL, finishR⟩ :=
    pairedLoop same 256 (by decide) l.path startR l.cursor r.cursor
      (l.neutral.symm ▸ neutralValid) (r.neutral.symm ▸ neutralValid)
      (l.snapshot.symm ▸ c.inputValid) (r.snapshot.symm ▸ d.inputValid)
  have runsL := l.path.append pathL
  have runsR := startR.append pathR
  have outputL := copyReplay c runsL finishL
  have outputR := copyReplay d runsR finishR
  have returnL := returnReplay c runsL finishL
  have returnR := returnReplay d runsR finishR
  have common := exitPublic same finishL finishR
  exact ⟨_, _, _, runsL.append (outputL.append returnL),
    runsR.append ((common.1.symm ▸ outputR).append (common.2.symm ▸ returnR))⟩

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

