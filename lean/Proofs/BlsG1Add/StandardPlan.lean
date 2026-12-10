import Proofs.BlsG1Add.Plan

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3300000

namespace Crypto.BlsG1Add.Standard

open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open EthLib.Cryptography.Bls (Fp G1)

def stages : List Stage :=
  let X1 : Operand := .first 0
  let Y1 : Operand := .first 1
  let Z1 : Operand := .first 2
  let X2 : Operand := .second 0
  let Y2 : Operand := .second 1
  let Z2 : Operand := .second 2
  let Z1Z1 : Operand := .temporary 0
  let Z2Z2 : Operand := .temporary 1
  let U1 : Operand := .temporary 2
  let U2 : Operand := .temporary 3
  let S1 : Operand := .temporary 4
  let S2 : Operand := .temporary 5
  let H : Operand := .temporary 6
  let I : Operand := .temporary 7
  let J : Operand := .temporary 8
  let R : Operand := .temporary 9
  let V : Operand := .temporary 10
  let T : Operand := .temporary 11
  let X : Operand := .temporary 12
  let Z : Operand := .temporary 14
  [⟨.mul, 0, Z1, Z1⟩, ⟨.mul, 1, Z2, Z2⟩, ⟨.mul, 2, X1, Z2Z2⟩, ⟨.mul, 3, X2, Z1Z1⟩,
   ⟨.mul, 11, Y1, Z2⟩, ⟨.mul, 4, T, Z2Z2⟩, ⟨.mul, 11, Y2, Z1⟩, ⟨.mul, 5, T, Z1Z1⟩,
   ⟨.sub, 6, U2, U1⟩, ⟨.add, 11, H, H⟩, ⟨.mul, 7, T, T⟩, ⟨.mul, 8, H, I⟩,
   ⟨.sub, 11, S2, S1⟩, ⟨.add, 9, T, T⟩, ⟨.mul, 10, U1, I⟩, ⟨.mul, 11, R, R⟩,
   ⟨.sub, 12, T, J⟩, ⟨.sub, 11, X, V⟩, ⟨.sub, 12, T, V⟩, ⟨.sub, 11, V, X⟩,
   ⟨.mul, 14, R, T⟩, ⟨.add, 11, S1, S1⟩, ⟨.mul, 7, T, J⟩, ⟨.sub, 13, Z, I⟩,
   ⟨.add, 11, Z1, Z2⟩, ⟨.mul, 7, T, T⟩, ⟨.sub, 11, I, Z1Z1⟩, ⟨.sub, 7, T, Z2Z2⟩, ⟨.mul, 14, I, H⟩]

def disjoint (stage : Stage) : Bool :=
  stage.left != .temporary stage.output && stage.right != .temporary stage.output

theorem outputs_disjoint : stages.all disjoint = true := by decide +kernel

theorem initialized : initializedAfter stages (fun _ => false) = true := by decide +kernel

theorem field_plan (p q : G1 Fp) (work : Fin 15 → Option Fp) :
    (runPlan Operation.field (BlsG1Double.pointInput p) (BlsG1Double.pointInput q) work stages).bind observed =
      some ((project p q).u1, (project p q).u2, (project p q).s1, (project p q).s2,
        (polynomial p q).x, (polynomial p q).y, (polynomial p q).z) := by rfl

end Crypto.BlsG1Add.Standard
