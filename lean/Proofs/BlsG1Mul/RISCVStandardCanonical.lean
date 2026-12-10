import Proofs.BlsG1Mul.RISCVStandardWorkspaceChildren
import Proofs.BlsG1Mul.Representation
import Mathlib.Tactic.FinCases

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem canonical_point_value {m : Arm64.Memory} {address : BitVec 64} {p : G1 Fp}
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

theorem double_canonical (s : CPU) {p : G1 Fp}
    (input : s.reg 10#5 = s.reg 2#5)
    (represented : pointValue s.mem (s.reg 2#5) = coordinates p) :
    ∀ i, Crypto.BlsG1Double.inputValue (Crypto.BlsG1Double.Standard.RISCV64.layout s) s.mem i < modulus := by
  intro i
  change fieldValue s.mem (s.reg 10#5 + BitVec.ofNat 64 (48 * i.val)) < modulus
  rw [input]
  exact canonical_point_value represented i

theorem add_canonical (s : CPU) {p q : G1 Fp}
    (first : s.reg 10#5 = s.reg 2#5 + 288#64)
    (second : s.reg 11#5 = s.reg 2#5 + 144#64)
    (left : pointValue s.mem (s.reg 2#5 + 288#64) = coordinates p)
    (right : pointValue s.mem (s.reg 2#5 + 144#64) = coordinates q) :
    ∀ side i, Crypto.BlsG1Add.inputValue (Crypto.BlsG1Add.Standard.RISCV64.layout s) s.mem side i < modulus := by
  intro side i
  cases side
  · change fieldValue s.mem (s.reg 10#5 + BitVec.ofNat 64 (48 * i.val)) < modulus
    rw [first]
    exact canonical_point_value left i
  · change fieldValue s.mem (s.reg 11#5 + BitVec.ofNat 64 (48 * i.val)) < modulus
    rw [second]
    exact canonical_point_value right i

#print axioms double_canonical
#print axioms add_canonical
end Crypto.BlsG1Mul.Standard.RISCV64
