import Proofs.BlsG1Mul.ARMChosen
import Proofs.BlsG1Double.Representation

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64 (State)
open Crypto.BlsG1Double (pointValue)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem selection_point (s out : State) (i : Fin 256) (sel : Selection s out i) :
    pointValue out.mem (s.sp + 144#64) =
      if scalarBit s i then pointValue s.mem (s.readReg64 .x20)
      else pointValue s.mem (s.sp + 144#64) := by
  cases bit : scalarBit s i with
  | false =>
    have word (j : Fin 18) := sel.words j
    simp only [bit, if_false] at word
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    have h4 := word 4
    have h5 := word 5
    have h6 := word 6
    have h7 := word 7
    have h8 := word 8
    have h9 := word 9
    have h10 := word 10
    have h11 := word 11
    have h12 := word 12
    have h13 := word 13
    have h14 := word 14
    have h15 := word 15
    have h16 := word 16
    have h17 := word 17
    simp [offset, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    simp [pointValue, fieldValue, readWords, BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
  | true =>
    have word (j : Fin 18) := sel.words j
    simp only [bit, if_true] at word
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    have h4 := word 4
    have h5 := word 5
    have h6 := word 6
    have h7 := word 7
    have h8 := word 8
    have h9 := word 9
    have h10 := word 10
    have h11 := word 11
    have h12 := word 12
    have h13 := word 13
    have h14 := word 14
    have h15 := word 15
    have h16 := word 16
    have h17 := word 17
    simp [offset, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    simp [pointValue, fieldValue, readWords, BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

#print axioms selection_point
end Crypto.BlsG1Mul.ARM64
