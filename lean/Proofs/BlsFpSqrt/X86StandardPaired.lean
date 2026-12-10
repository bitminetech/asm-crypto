import Proofs.BlsFpSqrt.X86StandardPublicDecision
import Proofs.BlsFpSqrt.X86StandardPublicTail
namespace Crypto.BlsFpSqrt.X86_64.Standard
open Crypto.BlsFpSqrt.X86_64 (chosen)
open X86
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def instructionBound : Nat := 512000

private theorem tail_count (s : Cpu) (ok : Bool) :
    (publicEvents decisionProgram s ++ publicEvents (tailProgram ok) (chosen s) ++ []).length ≤ 1000 := by
  simp only [List.length_append, List.length_nil, Nat.add_zero, Crypto.BlsFpPow.X86_64.observation_count]
  cases ok <;> decide +kernel

theorem tails_paired {fast : Bool} {base : Val} {c d : Invocation fast base} {s t x y : Cpu} {before : List Event}
    (same : SamePublic c d) (left : AfterSquare (c := c) s x before)
    (right : AfterSquare (c := d) t y before) :
    ∃ outS outT events, events.length ≤ 1000 ∧ Native c x events outS ∧ Native d y events outT ∧
      SerialResult c outS ∧ SerialResult d outT := by
  have decisionS := decision_exact left.value (squared_image left.value)
  have decisionT := decision_exact right.value (squared_image right.value)
  have a := ready_tail left.value decisionS.2
  have b := ready_tail right.value decisionT.2
  have codeS := decisionS.1.keeps_code (c.codeRights .sqrt) (squared_image left.value)
  have codeT := decisionT.1.keeps_code (d.codeRights .sqrt) (squared_image right.value)
  have finishS := tail_exact a codeS
  have finishT := tail_exact b codeT
  let e := publicEvents decisionProgram x ++ publicEvents (tailProgram (accepted c.cpu)) (chosen x)
  refine ⟨_, _, e ++ [], tail_count x (accepted c.cpu), .wrapper (decisionS.1.append finishS) (.done _), ?_, serial_result a, serial_result b⟩
  unfold e
  rw [decision_public same left.value right.value, tail_public same a b]
  exact .wrapper (decisionT.1.append finishT) (.done _)

theorem paired {fast : Bool} {base : Val} {c d : Invocation fast base} (same : SamePublic c d) :
    ∃ outS outT events, events.length ≤ instructionBound ∧ Native c c.cpu events outS ∧ Native d d.cpu events outT ∧
      SerialResult c outS ∧ SerialResult d outT := by
  obtain ⟨s, t, prefixEvents, prefixSize, left, right⟩ := powers_paired same
  obtain ⟨x, y, squareEvents, squareSize, leftSquare, rightSquare⟩ := squares_paired same left right
  obtain ⟨outS, outT, tailEvents, tailSize, pathS, pathT, resultS, resultT⟩ := tails_paired same leftSquare rightSquare
  refine ⟨outS, outT, prefixEvents ++ (squareEvents ++ tailEvents), ?_,
    left.path.append (leftSquare.path.append pathS), right.path.append (rightSquare.path.append pathT),
    resultS, resultT⟩
  simp only [List.length_append, instructionBound]
  omega

end Crypto.BlsFpSqrt.X86_64.Standard
