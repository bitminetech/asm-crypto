import Proofs.BlsG1Double.X86ADXEqual
import Lean.Util.CollectAxioms

open Crypto.BlsG1Double
open Crypto.BlsG1Double.Standard.X86_64.ADX

-- These assertions freeze the observable ABI and the intended external operation.
example (s : X86.Cpu) : (layout s).source = s.regs.get .rdi := rfl
example (s : X86.Cpu) : (layout s).destination = s.regs.get .rsi := rfl
example (p : X86.Val) : (pointRegion p).bytes = 144 := rfl
example (p : Crypto.BlsG1Neg.Point) :
    reference p = coordinates (EthLib.Cryptography.Bls.G1.double (decode p)) := rfl
example {base : X86.Val} (c : Invocation base) : Call base :=
  ⟨c⟩
example {base : X86.Val} (c : Invocation base) (out : X86.Cpu)
    (h : Result c out) :
    pointValue (Crypto.X86_64.byteView out.mem) (layout c.cpu).destination = reference (readPoint (Crypto.X86_64.byteView c.cpu.mem) (layout c.cpu).source) ∧
    out.regs.get .rax = 0#64 := ⟨h.value, h.status⟩
example : Crypto.Baseline.Stateless.Equal bls_g1_double_standard.requirements :=
  bls_g1_double_standard.equal

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsG1Double.Standard.X86_64.ADX.bls_g1_double_standard.equal
  let axioms ← collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun n => !allowed.contains n
  unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
