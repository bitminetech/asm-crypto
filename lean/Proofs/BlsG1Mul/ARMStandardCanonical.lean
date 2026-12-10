import Proofs.BlsG1Mul.ARMStandardResourcesSame
import Proofs.BlsG1Mul.GroupBridge
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp G1)

theorem canonical_point_value {m : Arm64.Memory} {address : Word} {p : G1 Fp}
    (represented : pointValue m address = coordinates p) (i : Fin 3) :
    fieldValue m (address+BitVec.ofNat 64 (48 * (i.val : Nat))) < modulus := by
  have x := congrArg (fun q : Nat × Nat × Nat => q.1) represented
  have y := congrArg (fun q : Nat × Nat × Nat => q.2.1) represented
  have z := congrArg (fun q : Nat × Nat × Nat => q.2.2) represented
  fin_cases i
  · change fieldValue m (address+0#64) < modulus
    rw [BitVec.add_zero,show fieldValue m address = fromFp p.x from x]
    exact p.x.lt
  · change fieldValue m (address+48#64) < modulus
    rw [show fieldValue m (address+48#64) = fromFp p.y from y]
    exact p.y.lt
  · change fieldValue m (address+96#64) < modulus
    rw [show fieldValue m (address+96#64) = fromFp p.z from z]
    exact p.z.lt

theorem child_double_input {base : Word} {s t : State} {p : G1 Fp}
    (entry : Prepared .double base s t) (value : pointValue s.mem s.sp = coordinates p) :
    ∀ i, BlsG1Double.inputValue (BlsG1Double.Standard.ARM64.layout t) t.mem i < modulus := by
  intro i
  have src : t.readReg64 .x0 = s.sp := by simpa (config := {decide := true}) using entry.first
  change fieldValue t.mem (t.readReg64 .x0+BitVec.ofNat 64 (48 * (i.val : Nat))) < modulus
  rw [src,entry.memory]
  exact canonical_point_value value i

theorem child_add_inputs {base : Word} {s t : State} {p q : G1 Fp}
    (entry : Prepared .add base s t) (left : pointValue s.mem (s.sp+288#64) = coordinates p)
    (right : pointValue s.mem (s.sp+144#64) = coordinates q) :
    ∀ second i, BlsG1Add.inputValue (BlsG1Add.ARM64.layout t) t.mem second i < modulus := by
  intro second i
  cases second
  · change fieldValue t.mem (t.readReg64 .x0+BitVec.ofNat 64 (48 * (i.val : Nat))) < modulus
    simp only [entry.first, entry.memory, if_neg (by decide : Child.add ≠ Child.finish)]
    exact canonical_point_value left i
  · have src : t.readReg64 .x1 = s.sp+144#64 := entry.second
    change fieldValue t.mem (t.readReg64 .x1+BitVec.ofNat 64 (48 * (i.val : Nat))) < modulus
    rw [src,entry.memory]
    exact canonical_point_value right i


#print axioms child_double_input
#print axioms child_add_inputs
end Crypto.BlsG1Mul.ARM64.Standard
