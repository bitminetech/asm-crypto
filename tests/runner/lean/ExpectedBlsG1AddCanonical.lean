import Proofs.BlsG1AddCanonicalEqual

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

namespace CheckX86
open Crypto.BlsG1Add
open Crypto.BlsG1Double (pointRegion pointValue coordinates decode onCurve)
open Crypto.BlsG1Add.Standard.X86_64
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
example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Add.Standard.X86_64.bls_g1_add.requirements := Crypto.BlsG1Add.Standard.X86_64.bls_g1_add.equal
end CheckX86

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
