import Proofs.BlsG1DoubleCanonicalEqual

namespace CheckARM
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

end CheckARM

namespace CheckRISCV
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

end CheckRISCV

namespace CheckX86
open Crypto.BlsG1Double
open Crypto.BlsG1Double.Standard.X86_64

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

end CheckX86

namespace CheckADX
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

end CheckADX
