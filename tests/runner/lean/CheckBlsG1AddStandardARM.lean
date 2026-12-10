import Proofs.BlsG1Add.ARMStandardEqual
import Lean.Util.CollectAxioms
namespace CheckARM
open Crypto.BlsG1Add
open Crypto.BlsG1Double (pointRegion pointValue coordinates decode onCurve)
open Crypto.BlsG1Add.Standard.ARM64
open Crypto.BlsG1Add.ARM64 (layout)
example (s : Arm64.State) : (layout s).first = s.readReg64 .x0 := rfl
example (s : Arm64.State) : (layout s).second = s.readReg64 .x1 := rfl
example (s : Arm64.State) : (layout s).destination = s.readReg64 .x2 := rfl
example (p : Crypto.Poly1305.Word) : (pointRegion p).bytes = 144 := rfl
example (p q : Crypto.BlsG1Neg.Point) : reference p q = coordinates (EthLib.Cryptography.Bls.G1.add (decode p) (decode q)) := rfl
example (p : EthLib.Cryptography.Bls.G1 EthLib.Cryptography.Bls.Fp) (h : p.z = 0) : onCurve p := Or.inl h
example {base : Crypto.Poly1305.Word} (c : Invocation base) (h₁ : onCurve (decode (firstPoint c.cpu))) (h₂ : onCurve (decode (secondPoint c.cpu))) : Call base := ⟨c, h₁, h₂⟩
example {base : Crypto.Poly1305.Word} (c : Invocation base) (out : Arm64.State) (h : Result c out) :
    pointValue (out.mem) (layout c.cpu).destination = reference (firstPoint c.cpu) (secondPoint c.cpu) ∧ out.readReg64 .x0 = 0#64 := ⟨h.value, h.status⟩
example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Add.Standard.ARM64.bls_g1_add.requirements := Crypto.BlsG1Add.Standard.ARM64.bls_g1_add.equal
end CheckARM

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsG1Add.Standard.ARM64.bls_g1_add.equal
  let axioms ← collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun n => !allowed.contains n
  unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
