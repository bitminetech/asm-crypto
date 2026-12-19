import Proofs.ModularSub

open Crypto.Baseline Crypto.P256.ModAdd
open Crypto.P256.ModSub (referenceDifference)
open EthLib.Base.ByteOrder (ofLE toLE)

example (a b m : NumberBytes) :
    referenceDifference a b m = toLE 32 ((ofLE a + ofLE m - ofLE b) % ofLE m) := rfl

namespace Crypto.Secp256k1.ModSub.ARM64.secp256k1_mod_sub
open Crypto.Ed25519.ScalarAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.ModSub.ARM64.Standard (encodeLimbs)

example : Stateless.Equal framed.requirements :=
  Crypto.P256.ModSub.ARM64.Standard.p256_mod_sub.equal
example {base : Address} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : framed.result c out) :
    let s := c.input.cpu
    out.cpu.readReg64 .x0 = 0 ∧ out.cpu.pc = s.readReg64 .lr ∧ out.fpcr = c.fpcr ∧
    Crypto.ARM64.Imported.ModeledCPUABI s out.cpu ∧ framed.stepBound c = 23 ∧
    encodeLimbs (readLimbs out.cpu.mem (s.readReg64 .x3)) =
      referenceDifference (encodeLimbs (readLimbs s.mem (s.readReg64 .x0)))
        (encodeLimbs (readLimbs s.mem (s.readReg64 .x1))) (encodeLimbs (readLimbs s.mem (s.readReg64 .x2))) :=
  ⟨h.1.returnCode, h.1.returns, h.2, h.1.abi, rfl, h.1.bytes⟩
end Crypto.Secp256k1.ModSub.ARM64.secp256k1_mod_sub

namespace Crypto.Secp256k1.ModSub.X86_64.secp256k1_mod_sub
open Crypto.Ed25519.ScalarAdd.X86_64 (readLimbs)
open Crypto.Secp256k1.ModSub.X86_64.Standard (specification encodeLimbs)

example : Stateless.Equal (specification 104).requirements :=
  Crypto.P256.ModSub.X86_64.Standard.p256_mod_sub.equal
example {base : Address} (c : (specification 104).Call base) (out : X86.Cpu)
    (h : (specification 104).result c out) :
    let s := c.cpu
    out.regs.get .rax = 0 ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (specification 104).stepBound c = 28 ∧
    encodeLimbs (readLimbs out.mem (s.regs.get .rcx)) =
      referenceDifference (encodeLimbs (readLimbs s.mem (s.regs.get .rdi)))
        (encodeLimbs (readLimbs s.mem (s.regs.get .rsi))) (encodeLimbs (readLimbs s.mem (s.regs.get .rdx))) :=
  ⟨h.returnCode, h.stack, rfl, h.outputBytes⟩
end Crypto.Secp256k1.ModSub.X86_64.secp256k1_mod_sub

namespace Crypto.Secp256k1.ModSub.RISCV64.secp256k1_mod_sub
open Crypto.Ed25519.ScalarAdd.RISCV64 (readLimbs)
open Crypto.Secp256k1.ModSub.RISCV64.Standard (sailTransfer specification)

private def encodeLimbs (w : Crypto.P256.ModAdd.Words) := toLE 32 w.value

example : Stateless.Equal (sailTransfer 104).specification.requirements :=
  Crypto.P256.ModSub.RISCV64.Standard.p256_mod_sub.equal
example {base : Address} (c : (specification 104).Call base) (out : Crypto.RISCV64.CPU)
    (h : (specification 104).result c out) :
    let s := c.cpu
    out.reg 10#5 = 0 ∧ out.pc = s.reg 1#5 ∧ (specification 104).stepBound c = 54 ∧
    encodeLimbs (readLimbs out.mem (s.reg 13#5)) =
      referenceDifference (encodeLimbs (readLimbs s.mem (s.reg 10#5)))
        (encodeLimbs (readLimbs s.mem (s.reg 11#5))) (encodeLimbs (readLimbs s.mem (s.reg 12#5))) :=
  ⟨h.returnCode, h.returns, rfl, h.bytes⟩
end Crypto.Secp256k1.ModSub.RISCV64.secp256k1_mod_sub
