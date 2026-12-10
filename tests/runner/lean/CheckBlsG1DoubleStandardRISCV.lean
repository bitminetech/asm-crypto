import Proofs.BlsG1Double.RISCVStandardEqual
import Lean.Util.CollectAxioms

open Crypto.BlsG1Double
open Crypto.BlsG1Double.Standard.RISCV64

-- These assertions freeze the observable ABI and the intended external operation.
example (s : Crypto.RISCV64.CPU) : (layout s).source = s.reg 10#5 := rfl
example (s : Crypto.RISCV64.CPU) : (layout s).destination = s.reg 11#5 := rfl
example (p : Crypto.RISCV64.Addr) : (pointRegion p).bytes = 144 := rfl
example (p : Crypto.BlsG1Neg.Point) :
    reference p = coordinates (EthLib.Cryptography.Bls.G1.double (decode p)) := rfl
example {base : Crypto.RISCV64.Addr} (c : Invocation base) : Call base :=
  ⟨c⟩
example {base : Crypto.RISCV64.Addr} (c : Invocation base) (out : Crypto.RISCV64.CPU)
    (h : Result c out) :
    pointValue out.mem (layout c.cpu).destination = reference (readPoint c.cpu.mem (layout c.cpu).source) ∧
    out.reg 10#5 = 0#64 := ⟨h.value, h.status⟩
example : Crypto.Baseline.Stateless.Equal bls_g1_double_standard.requirements :=
  bls_g1_double_standard.equal

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsG1Double.Standard.RISCV64.bls_g1_double_standard.equal
  let axioms ← collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun n => !allowed.contains n
  unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
