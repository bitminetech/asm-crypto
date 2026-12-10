import Proofs.BlsG1Add.X86ADXEqual
import Lean.Util.CollectAxioms
namespace CheckADX
open Crypto.BlsG1Add
open Crypto.BlsG1Double (pointRegion pointValue coordinates decode onCurve)
open Crypto.BlsG1Add.Standard.X86_64.ADX
open Crypto.BlsG1Add.X86_64 (layout)
example (s : X86.Cpu) : (layout s).first = s.regs.get .rdi := rfl
example (s : X86.Cpu) : (layout s).second = s.regs.get .rsi := rfl
example (s : X86.Cpu) : (layout s).destination = s.regs.get .rdx := rfl
example (p : X86.Val) : (pointRegion p).bytes = 144 := rfl
example (p q : Crypto.BlsG1Neg.Point) : reference p q = coordinates (EthLib.Cryptography.Bls.G1.add (decode p) (decode q)) := rfl
example (p : EthLib.Cryptography.Bls.G1 EthLib.Cryptography.Bls.Fp) (h : p.z = 0) : onCurve p := Or.inl h
example {base : X86.Val} (c : Invocation base) (h₁ : onCurve (decode (firstPoint c.cpu))) (h₂ : onCurve (decode (secondPoint c.cpu))) : Call base := ⟨c, h₁, h₂⟩
example {base : X86.Val} (c : Invocation base) (out : X86.Cpu) (h : Result c out) :
    pointValue (Crypto.X86_64.byteView out.mem) (layout c.cpu).destination = reference (firstPoint c.cpu) (secondPoint c.cpu) ∧ out.regs.get .rax = 0#64 := ⟨h.value, h.status⟩
example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Add.Standard.X86_64.ADX.bls_g1_add.requirements := Crypto.BlsG1Add.Standard.X86_64.ADX.bls_g1_add.equal
end CheckADX

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsG1Add.Standard.X86_64.ADX.bls_g1_add.equal
  let axioms ← collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun n => !allowed.contains n
  unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
