import Proofs.KzgBlobToPoly.RISCVTrace
import Proofs.KzgBlobToPoly.RISCVSchedule

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.Kzg.FrFromBytes (parse)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8)

theorem borrowed_inputs {base : Addr} (c : Invocation base) : inputs c.borrowed = inputs c := by
  have vec : inputVector (n := c.n) c.borrowed.cpu.mem (c.borrowed.cpu.reg 10#5) =
      inputVector c.cpu.mem (c.cpu.reg 10#5) := by
    apply Vector.ext
    intro j _
    simp only [inputVector, Vector.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (restricted_read8 _ _ _)
  exact congrArg (fun v => List.ofFn (EthLib.Cryptography.Kzg.fieldElementBytes v)) vec

private theorem Iteration.accept_status {base : Addr} {c : Invocation base} {s out : CPU}
    {i : Nat} {events : List (List Access)} (progress : Progress c s i)
    (step : Iteration c s out i events) (inside : i < (outputs c).length) :
    out.reg 10#5 = 0 := by
  have index := Nat.lt_of_lt_of_le inside (outputs_bounded c)
  have outcome := (congrArg parse (input_preserved index progress.keptInput)).trans (parse_accepts c inside)
  rw [getElem?_pos (outputs c) i inside] at outcome
  rw [step.status, Crypto.Kzg.FrFromBytes.status, outcome]
  rfl

private theorem Iteration.reject_status {base : Addr} {c : Invocation base} {s out : CPU}
    {i : Nat} {events : List (List Access)} (progress : Progress c s i)
    (step : Iteration c s out i events) (firstBad : i = (outputs c).length) (index : i < c.n) :
    out.reg 10#5 = 10 := by
  have outcome := (congrArg parse (input_preserved index progress.keptInput)).trans (parse_rejects c firstBad index)
  rw [step.status, Crypto.Kzg.FrFromBytes.status, outcome]
  rfl

structure MatchedLoop {base : Addr} (c d : Invocation base) (s t a b : CPU)
    (events : List (List Access)) : Prop where
  left : Path base s events a
  right : Path base t events b
  leftExit : ExitPoint c a
  rightExit : ExitPoint d b
  leftOutput : Progress c a (outputs c).length
  rightOutput : Progress d b (outputs d).length

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4500000 in
theorem loop_matched {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    {s t : CPU} {i : Nat} (left : Cursor c s i) (right : Cursor d t i)
    (progressA : Progress c s i) (progressB : Progress d t i) (validSoFar : i ≤ (outputs c).length) :
    ∃ a b events, MatchedLoop c d s t a b events := by
  have equalLength := congrArg List.length same.outputs
  induction fuel : (outputs c).length - i generalizing s t i with
  | zero =>
    have stopped : i = (outputs c).length := by omega
    have stoppedB := stopped.trans equalLength
    by_cases complete : i = c.n
    · have leftLast : Cursor c s c.n := complete ▸ left
      have rightLast : Cursor d t d.n := (complete.trans same.count) ▸ right
      obtain ⟨aPath, aExit, _, aMem⟩ := exit_on_success leftLast progressA.resources
      obtain ⟨bPath, bExit, _, bMem⟩ := exit_on_success rightLast progressB.resources
      have eq := success_matched same left right complete
      rw [← eq] at bPath
      exact ⟨_, _, successfulTailTrace s, aPath, bPath, aExit, bExit, stopped ▸ progressA.with_memory aMem,
        stoppedB ▸ progressB.with_memory bMem⟩
    · have hi : i < c.n := by have := outputs_bounded c; omega
      have hiB : i < d.n := same.count ▸ hi
      obtain ⟨a, aEvents, aStep⟩ := iteration left hi progressA.resources
      obtain ⟨b, bEvents, bStep⟩ := iteration right hiB progressB.resources
      have eq := Iteration.matched same left right hi progressA progressB aStep bStep
      have aProgress := progressA.reject aStep stopped hi
      have bProgress := progressB.reject bStep stoppedB hiB
      have aCode := aStep.reject_status progressA stopped hi
      have bCode := bStep.reject_status progressB stoppedB hiB
      obtain ⟨aPath, aExit, _, aMem⟩ := exit_on_reject left aStep aProgress.resources aCode
      obtain ⟨bPath, bExit, _, bMem⟩ := exit_on_reject right bStep bProgress.resources bCode
      have tailEq := failure_matched (aStep.returned.trans bStep.returned.symm)
      have bCombined := bStep.path.append bPath
      rw [← eq, ← tailEq] at bCombined
      exact ⟨_, _, aEvents ++ failingTailTrace a, aStep.path.append aPath, bCombined, aExit, bExit,
        stopped ▸ aProgress.with_memory aMem, stoppedB ▸ bProgress.with_memory bMem⟩
  | succ rest ih =>
    have inside : i < (outputs c).length := by omega
    have insideB : i < (outputs d).length := equalLength ▸ inside
    have hi := Nat.lt_of_lt_of_le inside (outputs_bounded c)
    have hiB := Nat.lt_of_lt_of_le insideB (outputs_bounded d)
    obtain ⟨a, aEvents, aStep⟩ := iteration left hi progressA.resources
    obtain ⟨b, bEvents, bStep⟩ := iteration right hiB progressB.resources
    have eq := Iteration.matched same left right hi progressA progressB aStep bStep
    have aProgress := progressA.accept aStep inside
    have bProgress := progressB.accept bStep insideB
    have aCode := aStep.accept_status progressA inside
    have bCode := bStep.accept_status progressB insideB
    obtain ⟨aPath, aNext, aMem⟩ := resume left aStep aProgress.resources aCode
    obtain ⟨bPath, bNext, bMem⟩ := resume right bStep bProgress.resources bCode
    have tailEq := resume_matched (aStep.returned.trans bStep.returned.symm) aCode bCode
    obtain ⟨outA, outB, events, more⟩ := ih aNext bNext (aProgress.with_memory aMem)
      (bProgress.with_memory bMem) (by omega) (by omega)
    have bCombined := (bStep.path.append bPath).append more.right
    rw [← eq, ← tailEq] at bCombined
    exact ⟨outA, outB, aEvents ++ resumeTrace a ++ events, (aStep.path.append aPath).append more.left,
      bCombined, more.leftExit, more.rightExit, more.leftOutput, more.rightOutput⟩

abbrev EndState := CPU × Machine

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : EndState) : Prop :=
  NativeExecution env.schedule 0 env.machine c.cpu events out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2

theorem paired {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    (envA : c.Environment) (envB : d.Environment) :
    ∃ outA outB events, SailExecution c envA events outA ∧ SailExecution d envB events outB := by
  have borrowed : SamePublic c.borrowed d.borrowed :=
    ⟨same.stack, same.output, same.input, same.countPointer, same.count, same.link,
      (borrowed_inputs c).trans (same.encodings.trans (borrowed_inputs d).symm)⟩
  have startA := entry_path c.borrowed
  have startB := entry_path d.borrowed
  obtain ⟨a, b, body, loop⟩ := loop_matched borrowed (initialized c.borrowed) (initialized d.borrowed)
    (progress_start c.borrowed startA) (progress_start d.borrowed startB) (Nat.zero_le _)
  have lastA := leave_path loop.leftExit loop.leftOutput.resources
  have lastB := leave_path loop.rightExit loop.rightOutput.resources
  have walkA := (startA.append loop.left).append lastA
  have walkB := (startB.append loop.right).append lastB
  rw [← entry_matched borrowed, ← leave_matched borrowed loop.leftExit loop.rightExit] at walkB
  obtain ⟨_, sailA, endA, runA, agreeA, sysA, _, _, _, _⟩ := realize_path c envA walkA
  obtain ⟨_, sailB, endB, runB, agreeB, sysB, _, _, _, _⟩ := realize_path d envB walkB
  exact ⟨(endA, sailA), (endB, sailB), _, ⟨runA, agreeA, sysA⟩, ⟨runB, agreeB, sysB⟩⟩

end Crypto.Kzg.BlobToPoly.RISCV64
