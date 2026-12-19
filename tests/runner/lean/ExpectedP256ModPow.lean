import Proofs.P256ModPowEqual

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

open Crypto.P256.ModMul (NumberBytes)
open Crypto.Baseline

-- The environment can leave the borrowed state unchanged at every step.
private def quiet : AccessEvent := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

private theorem quiet_allowed (b : BorrowScope) : EnvironmentAccess b quiet :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

open Crypto.P256.ModPow (referenceBytes)
open EthLib.Base.ByteOrder (ofLE toLE)

example (a e m : NumberBytes) :
    referenceBytes m a e = toLE 32
      (((((ofLE a : Int) * 1 * (2^256).gcdA (ofLE m)) % (ofLE m : Int)).toNat ^ ofLE e) *
        2^256 % ofLE m) := rfl

private def encode (w : Crypto.P256.ModAdd.Words) := toLE 32 w.value

namespace Crypto.Secp256k1.ModPow.ARM64.secp256k1_mod_pow
open Crypto.P256.ModAdd.ARM64 (readLimbs)

example {base : Address} (c : Call base) : Nonempty (framed.Environment c) :=
  ⟨fun _ s => s, fun _ _ => quiet, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => quiet_allowed _⟩

example : Stateless.Equal framed.requirements :=
  Crypto.P256.ModPow.ARM64.p256_mod_pow.equal
example {base : Address} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : framed.result c out) :
    let s := c.input.cpu
    out.cpu.readReg64 .x0 = 0 ∧ out.cpu.pc = s.readReg64 .lr ∧ out.fpcr = c.fpcr ∧
    Crypto.ARM64.Imported.ModeledCPUABI s out.cpu ∧ framed.stepBound c = 120359 ∧
    encode (readLimbs out.cpu.mem (s.readReg64 .x3)) =
      referenceBytes (encode (readLimbs s.mem (s.readReg64 .x2)))
        (encode (readLimbs s.mem (s.readReg64 .x0))) (encode (readLimbs s.mem (s.readReg64 .x1))) :=
  ⟨h.1.success, h.1.returns, h.2, h.1.abi, rfl, h.1.bytes⟩

end Crypto.Secp256k1.ModPow.ARM64.secp256k1_mod_pow

namespace Crypto.Secp256k1.ModPow.X86_64.secp256k1_mod_pow
open Crypto.P256.ModMul.X86_64 (readLimbs)

example {base : Address} (c : Invocation base) : Nonempty (specification.Environment c) :=
  ⟨fun _ s => s.mem, fun _ _ => quiet, fun _ _ => KeepsBorrowed.refl _ _, fun _ _ => quiet_allowed _⟩

example : Stateless.Equal specification.requirements :=
  Crypto.P256.ModPow.X86_64.p256_mod_pow.equal
example {base : Address} (c : Invocation base) (out : X86.Cpu) (h : specification.result c out) :
    let s := c.cpu
    out.regs.get .rax = 0 ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    encode (readLimbs out.mem (s.regs.get .rcx)) =
      referenceBytes (encode (readLimbs s.mem (s.regs.get .rdx)))
        (encode (readLimbs s.mem (s.regs.get .rdi))) (encode (readLimbs s.mem (s.regs.get .rsi))) :=
  ⟨h.success, h.stackPointer, h.returns, h.bytes⟩

end Crypto.Secp256k1.ModPow.X86_64.secp256k1_mod_pow

namespace Crypto.Secp256k1.ModPow.RISCV64.secp256k1_mod_pow
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

open Crypto.RISCV64.SailPort

example {base : Address} (c : Invocation base)
    (machine : Machine) (board : ScalarBoard machine) (initial : StateAgrees machine c.cpu)
    (placed : ∀ r, ChunkCodePlacement ((imagesAt base).bytes r) ((imagesAt base).address r) c.cpu.mem)
    (ram : ∀ p, (scopeAt base c.cpu).protected p → RAMWindow p 1) :
    Nonempty (sailTransfer.specification.Environment c) :=
  ⟨⟨⟨fun _ s => s.mem, fun _ _ _ _ => rfl⟩, fun _ _ => quiet, fun _ _ => quiet_allowed _⟩,
    machine, board, initial, placed, ram⟩

example : Stateless.Equal sailTransfer.specification.requirements :=
  Crypto.P256.ModPow.RISCV64.p256_mod_pow.equal
example {base : Address} (c : Invocation base) (out : Crypto.RISCV64.CPU) (h : symbolic.result c out) :
    let s := c.cpu
    out.reg 10 = 0 ∧ out.pc = s.reg 1 ∧ out.reg 2 = s.reg 2 ∧
    encode (readLimbs out.mem (s.reg 13)) =
      referenceBytes (encode (readLimbs s.mem (s.reg 12)))
        (encode (readLimbs s.mem (s.reg 10))) (encode (readLimbs s.mem (s.reg 11))) :=
  ⟨h.success, h.returns, h.stackPointer, h.bytes⟩

end Crypto.Secp256k1.ModPow.RISCV64.secp256k1_mod_pow
