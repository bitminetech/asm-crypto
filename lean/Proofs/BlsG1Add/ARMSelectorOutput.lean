import Proofs.BlsG1Add.ARMSelectorLoop
import Proofs.BlsG1Add.ARMSelectorPredicates
import Proofs.BlsG1Double.Output
import Proofs.BlsG1Add.Representation

set_option autoImplicit false

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates readPoint decode)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp G1)

theorem chosen_output (s : State) :
    pointValue (selectionMemory s 18) (destination s) =
      pointValue s.mem ((selectedCandidate s).address s) :=
  BlsG1Double.chosen_point s.mem (destination s) ((selectedCandidate s).address s) 0#64 true

structure SelectorValues (s : State) (first second : BlsG1Neg.Point) : Prop where
  originalFirst : pointValue s.mem (Candidate.first.address s) = coordinates (decode first)
  originalSecond : pointValue s.mem (Candidate.second.address s) = coordinates (decode second)
  generic : pointValue s.mem (Candidate.generic.address s) = coordinates (polynomial (decode first) (decode second))
  doubled : pointValue s.mem (Candidate.doubled.address s) = coordinates (decode first).double
  infinity : pointValue s.mem (Candidate.infinity.address s) = coordinates (G1.zero : G1 Fp)
  firstInfinity : s.readReg64 .x7 = boolWord (fromFp (decode first).z == 0)
  secondInfinity : s.readReg64 .x6 = boolWord (fromFp (decode second).z == 0)
  u : s.readReg64 .x5 = boolWord (fromFp (project (decode first) (decode second)).u1 ==
    fromFp (project (decode first) (decode second)).u2)
  v : s.readReg64 .x4 = boolWord (fromFp (project (decode first) (decode second)).s1 ==
    fromFp (project (decode first) (decode second)).s2)

private theorem flag_bit (b : Bool) : (boolWord b != 0) = b := by cases b <;> rfl

theorem select_output (s : State) (first second : BlsG1Neg.Point) (values : SelectorValues s first second) :
    pointValue (selectionMemory s 18) (destination s) = reference first second := by
  rw [chosen_output, reference, select_matches_reference]
  unfold selectedCandidate
  rw [map_select (fun c : Candidate => pointValue s.mem (c.address s))]
  rw [values.originalFirst, values.originalSecond, values.generic, values.doubled, values.infinity,
    values.firstInfinity, values.secondInfinity, values.u, values.v]
  simp only [flag_bit]

end Crypto.BlsG1Add.ARM64
