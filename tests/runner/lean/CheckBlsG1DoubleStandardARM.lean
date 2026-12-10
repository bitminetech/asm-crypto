import Proofs.BlsG1Double.ARMStandardEqual
import Lean.Util.CollectAxioms

open Crypto.BlsG1Double
open Crypto.BlsG1Double.Standard.ARM64

-- These assertions freeze the observable ABI and the intended external operation.
example (s : Arm64.State) : (layout s).source = s.readReg64 .x0 := rfl
example (s : Arm64.State) : (layout s).destination = s.readReg64 .x1 := rfl
example (p : Crypto.Poly1305.Word) : (pointRegion p).bytes = 144 := rfl
example (p : Crypto.BlsG1Neg.Point) :
    reference p = coordinates (EthLib.Cryptography.Bls.G1.double (decode p)) := rfl
example {base : Crypto.Poly1305.Word} (c : Invocation base) (aligned : base.toNat % 4 = 0) : Call base :=
  ⟨c, aligned⟩
example {base : Crypto.Poly1305.Word} (c : Invocation base) (out : Arm64.State)
    (h : Result c out) :
    pointValue out.mem (layout c.cpu).destination = reference (readPoint c.cpu.mem (layout c.cpu).source) ∧
    out.readReg64 .x0 = 0#64 := ⟨h.value, h.status⟩
example : Crypto.Baseline.Stateless.Equal bls_g1_double_standard.requirements :=
  bls_g1_double_standard.equal

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsG1Double.Standard.ARM64.bls_g1_double_standard.equal
  let axioms ← collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun n => !allowed.contains n
  unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
