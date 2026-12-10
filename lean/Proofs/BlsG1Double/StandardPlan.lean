import Proofs.BlsG1Double.Arithmetic

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace Crypto.BlsG1Double.Standard

open EthLib.Cryptography.Bls (Fp G1)

def stages : List Stage :=
  let X := Operand.input 0
  let Y := Operand.input 1
  let Z := Operand.input 2
  let A := Operand.temporary 0
  let B := Operand.temporary 1
  let C := Operand.temporary 2
  let D := Operand.temporary 3
  let E := Operand.temporary 4
  let F := Operand.temporary 5
  let T := Operand.temporary 6
  let Xout := Operand.temporary 7
  let U := Operand.temporary 1
  [⟨.mul, 0, X, X⟩, ⟨.mul, 1, Y, Y⟩, ⟨.mul, 2, B, B⟩,
   ⟨.add, 6, X, B⟩, ⟨.mul, 1, T, T⟩, ⟨.sub, 6, U, A⟩, ⟨.sub, 1, T, C⟩,
   ⟨.add, 3, U, U⟩, ⟨.add, 4, A, A⟩, ⟨.add, 1, E, A⟩, ⟨.mul, 5, U, U⟩,
   ⟨.add, 6, D, D⟩, ⟨.sub, 7, F, T⟩, ⟨.sub, 6, D, Xout⟩, ⟨.mul, 5, U, T⟩,
   ⟨.add, 6, C, C⟩, ⟨.add, 4, T, T⟩, ⟨.add, 6, E, E⟩,
   ⟨.sub, 8, F, T⟩, ⟨.add, 6, Y, Y⟩, ⟨.mul, 9, T, Z⟩]

def disjoint (s : Stage) : Bool :=
  s.left != .temporary s.output && s.right != .temporary s.output

theorem stage_outputs_disjoint : stages.all disjoint = true := by decide +kernel

abbrev read {α : Type} := @Crypto.BlsG1Double.Operand.read α
abbrev run {α : Type} := @Crypto.BlsG1Double.runPlan α
abbrev output {α : Type} := @Crypto.BlsG1Double.output α

theorem field_plan (p : G1 Fp) (work : Fin 10 → Option Fp) :
    (run Crypto.BlsG1Double.Operation.field (Crypto.BlsG1Double.pointInput p) work stages).bind output =
      some ((Crypto.BlsG1Double.arithmetic p).x, (Crypto.BlsG1Double.arithmetic p).y,
        (Crypto.BlsG1Double.arithmetic p).z) := by rfl


theorem run_map (ip : Fin 3 → Fp) (work : Fin 10 → Option Fp) (plan : List Stage) :
    run Crypto.BlsG1Double.Operation.residue (Crypto.BlsFp6Mul.fromFp ∘ ip)
      (fun i => (work i).map Crypto.BlsFp6Mul.fromFp) plan =
      (run Crypto.BlsG1Double.Operation.field ip work plan).map
        (fun w i => (w i).map Crypto.BlsFp6Mul.fromFp) :=
  Crypto.BlsG1Double.runPlan_map ip work plan

theorem residue_plan (p : G1 Fp) (work : Fin 10 → Option Fp) :
    (run Crypto.BlsG1Double.Operation.residue (Crypto.BlsFp6Mul.fromFp ∘ Crypto.BlsG1Double.pointInput p)
      (fun i => (work i).map Crypto.BlsFp6Mul.fromFp) stages).bind output =
      some (Crypto.BlsG1Double.coordinates (Crypto.BlsG1Double.arithmetic p)) := by
  rw [run_map]
  have observed := field_plan p work
  cases h : run Crypto.BlsG1Double.Operation.field (Crypto.BlsG1Double.pointInput p) work stages with
  | none => simp [h] at observed
  | some result =>
    rw [h] at observed
    simp only [Option.bind_some] at observed ⊢
    unfold output Crypto.BlsG1Double.output at observed ⊢
    cases a : result 7 <;> cases b : result 8 <;> cases c : result 9 <;>
      simp_all [Crypto.BlsG1Double.coordinates]

#print axioms stage_outputs_disjoint
#print axioms residue_plan

end Crypto.BlsG1Double.Standard
