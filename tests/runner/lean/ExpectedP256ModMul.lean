import Proofs.P256ModMulEqual
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

open Crypto.Baseline Crypto.P256.ModMul
local instance : Crypto.Ed25519.ScalarMul.ModulusLayout := Crypto.Ed25519.ScalarMul.secp256k1Layout
open EthLib.Base.ByteOrder (ofLE toLE)

example (a b m : NumberBytes) :
    referenceBytes m a b = toLE 32
      (((ofLE a : Int) * (ofLE b : Int) * (2^256).gcdA (ofLE m)) % (ofLE m : Int)).toNat := rfl

namespace Crypto.Secp256k1.ModMul.ARM64.secp256k1_mod_mul
open Crypto.P256.ModAdd.ARM64
open Crypto.Ed25519.ScalarMul.ARM64.Standard (encodeLimbs)

example : Stateless.Equal framed.requirements :=
  Crypto.P256.ModMul.ARM64.Standard.p256_mod_mul.equal
example {base : Address} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : framed.result c out) :
    let s := c.input.cpu
    out.cpu.readReg64 .x0 = 0 ∧ out.cpu.pc = s.readReg64 .lr ∧ out.fpcr = c.fpcr ∧
    Crypto.ARM64.Imported.ModeledCPUABI s out.cpu ∧ framed.stepBound c = 224 ∧
    encodeLimbs (readLimbs out.cpu.mem (s.readReg64 .x3)) =
      referenceBytes (encodeLimbs (readLimbs s.mem (s.readReg64 .x2)))
        (encodeLimbs (readLimbs s.mem (s.readReg64 .x0))) (encodeLimbs (readLimbs s.mem (s.readReg64 .x1))) :=
  ⟨h.1.returnCode, h.1.returns, h.2, h.1.abi, rfl, h.1.bytes⟩
end Crypto.Secp256k1.ModMul.ARM64.secp256k1_mod_mul

namespace Crypto.Secp256k1.ModMul.X86_64.secp256k1_mod_mul
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.Ed25519.ScalarMul.X86_64.Standard (specification)
open Crypto.Ed25519.ScalarMul.X86_64 (encoded)

example : Stateless.Equal specification.requirements :=
  Crypto.P256.ModMul.X86_64.Standard.p256_mod_mul.equal
example {base : Address} (c : specification.Call base) (out : X86.Cpu)
    (h : specification.result c out) :
    let s := c.cpu
    out.regs.get .rax = 0 ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    specification.stepBound c = 294 ∧
    encoded (readLimbs out.mem (s.regs.get .rcx)) =
      referenceBytes (encoded (readLimbs s.mem (s.regs.get .rdx)))
        (encoded (readLimbs s.mem (s.regs.get .rdi))) (encoded (readLimbs s.mem (s.regs.get .rsi))) :=
  ⟨h.returnCode, h.stack, show Crypto.Ed25519.ScalarMul.X86_64.code.length = 294 from by decide +kernel, h.result⟩
end Crypto.Secp256k1.ModMul.X86_64.secp256k1_mod_mul

namespace Crypto.Secp256k1.ModMul.RISCV64.secp256k1_mod_mul
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Ed25519.ScalarMul.RISCV64.Standard (sailTransfer specification)

private def encodeLimbs (w : Crypto.P256.ModAdd.Words) := toLE 32 w.value

example : Stateless.Equal sailTransfer.specification.requirements :=
  Crypto.P256.ModMul.RISCV64.Standard.p256_mod_mul.equal
example {base : Address} (c : specification.Call base) (out : Crypto.RISCV64.CPU)
    (h : specification.result c out) :
    let s := c.cpu
    out.reg 10#5 = 0 ∧ out.pc = s.reg 1#5 ∧ specification.stepBound c = 401 ∧
    encodeLimbs (readLimbs out.mem (s.reg 13#5)) =
      referenceBytes (encodeLimbs (readLimbs s.mem (s.reg 12#5)))
        (encodeLimbs (readLimbs s.mem (s.reg 10#5))) (encodeLimbs (readLimbs s.mem (s.reg 11#5))) :=
  by
    refine ⟨h.returnCode, h.pc, Crypto.Ed25519.ScalarMul.RISCV64.checkedDecode.2, ?_⟩
    have result := h.output
    simp only [Crypto.Ed25519.ScalarMul.RISCV64.Standard.expected,
      Crypto.P256.ModMul.RISCV64.resultRegion, Crypto.P256.ModMul.RISCV64.leftRegion,
      Crypto.P256.ModMul.RISCV64.rightRegion, Crypto.P256.ModMul.RISCV64.constantRegion,
      Crypto.Ed25519.ScalarMul.RISCV64.reorder_effect] at result
    exact result
end Crypto.Secp256k1.ModMul.RISCV64.secp256k1_mod_mul
