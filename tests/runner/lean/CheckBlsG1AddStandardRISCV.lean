import Proofs.BlsG1Add.RISCVStandardEqual
import Lean.Util.CollectAxioms
namespace CheckRISCV
open Crypto.BlsG1Add
open Crypto.BlsG1Double (pointRegion pointValue coordinates decode onCurve)
open Crypto.BlsG1Add.Standard.RISCV64
example (s : Crypto.RISCV64.CPU) : (layout s).first = s.reg 10#5 := rfl
example (s : Crypto.RISCV64.CPU) : (layout s).second = s.reg 11#5 := rfl
example (s : Crypto.RISCV64.CPU) : (layout s).destination = s.reg 12#5 := rfl
example (p : Crypto.RISCV64.Addr) : (pointRegion p).bytes = 144 := rfl
example (p q : Crypto.BlsG1Neg.Point) : reference p q = coordinates (EthLib.Cryptography.Bls.G1.add (decode p) (decode q)) := rfl
example (p : EthLib.Cryptography.Bls.G1 EthLib.Cryptography.Bls.Fp) (h : p.z = 0) : onCurve p := Or.inl h
example {base : Crypto.RISCV64.Addr} (c : Invocation base) (h₁ : onCurve (decode (firstPoint c.cpu))) (h₂ : onCurve (decode (secondPoint c.cpu))) : Call base := ⟨c, h₁, h₂⟩
example {base : Crypto.RISCV64.Addr} (c : Invocation base) (out : Crypto.RISCV64.CPU) (h : Result c out) :
    pointValue (out.mem) (layout c.cpu).destination = reference (firstPoint c.cpu) (secondPoint c.cpu) ∧ out.reg 10#5 = 0#64 := ⟨h.value, h.status⟩
example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Add.Standard.RISCV64.bls_g1_add.requirements := Crypto.BlsG1Add.Standard.RISCV64.bls_g1_add.equal
end CheckRISCV

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsG1Add.Standard.RISCV64.bls_g1_add.equal
  let axioms ← collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun n => !allowed.contains n
  unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
