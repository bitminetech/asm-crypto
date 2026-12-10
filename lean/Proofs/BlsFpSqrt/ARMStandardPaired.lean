import Proofs.BlsFpSqrt.ARMStandardPublicPower
import Proofs.BlsFpSqrt.ARMStandardPublicSquare
import Proofs.BlsFpSqrt.ARMStandardPublicDecision
import Proofs.BlsFpSqrt.ARMStandardPublicTail

namespace Crypto.BlsFpSqrt.ARM64.Standard

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFpSqrt.ARM64 (compare chosen)
open Crypto.ARM64.Linked (LinkedExecution)

def instructionBound : Nat := 231000

set_option maxHeartbeats 2000000 in
theorem paired {base : Address} {c d : Invocation base} (same : SamePublic c d) :
    ∃ outS outT trace, trace.length ≤ instructionBound ∧
      LinkedExecution (imageAt base) c.cpu trace outS ∧
      LinkedExecution (imageAt base) d.cpu trace outT ∧
      SerialResult c outS ∧ SerialResult d outT := by
  obtain ⟨first, firstN, firstS, firstT⟩ := entered_pair same
  obtain ⟨p, q, pow, powN, powS, powT, poweredS, poweredT⟩ := power_pair same firstS firstT
  obtain ⟨s, t, sq, sqN, sqS, sqT, squaredS, squaredT⟩ := squares_paired same poweredS poweredT
    (firstS.append powS) (firstT.append powT)
  have startS := (firstS.append powS).append sqS
  have startT := (firstT.append powT).append sqT
  obtain ⟨test, testS, resultS, decisionS⟩ := body_after_square c poweredS squaredS startS
  obtain ⟨other, testT, resultT, decisionT⟩ := body_after_square d poweredT squaredT startT
  have gs := scan_grants c squaredS startS
  have gt := scan_grants d squaredT startT
  have common := decision_pair same squaredS squaredT resultS resultT gs.1 gs.2 gt.1 gt.2 decisionS decisionT
  have middleS := startS.append testS
  have testT' : LinkedExecution (imageAt base) t test (chosen t) := common.symm ▸ testT
  have middleT := startT.append testT'
  obtain ⟨last, lastN, lastS, lastT⟩ := tail_pair same resultS resultT middleS middleT
  have testN : test.length = 23 := by
    obtain ⟨early, seen, form⟩ := decisionS.observed
    rw [form, List.length_append, seen.event_count]
    change compare.length + 1 = 23
    decide +kernel
  refine ⟨_, _, _, ?_, middleS.append lastS, middleT.append lastT,
    serial_result resultS, serial_result resultT⟩
  simp only [List.length_append, firstN, sqN, testN, instructionBound,
    Crypto.BlsFpPow.ARM64.Standard.instructionBound] at *
  omega

end Crypto.BlsFpSqrt.ARM64.Standard
