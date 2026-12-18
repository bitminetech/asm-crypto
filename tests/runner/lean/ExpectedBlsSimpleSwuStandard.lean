import Proofs.BlsSimpleSwu.ARMFPCR
import Proofs.BlsSimpleSwu.X86Equal
import Proofs.BlsSimpleSwu.RISCVEqual
import Reference.BlsSimpleSwu

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

open Crypto.Baseline
namespace Crypto.BlsSimpleSwu

open Crypto.BlsFp6Mul (fromFp2 toFp2)

private def expected (u : Value) :=
  (EthLib.Cryptography.Bls.HashToCurve.simpleSwu (toFp2 u)).toOption.map
    (fun p => (fromFp2 p.1, fromFp2 p.2))

example (u : Value) : reference u = expected u := rfl
example (u : Value) : status u = if (expected u).isSome then 0#64 else 10#64 := rfl

namespace ARM64

example : Stateless.Equal specification.requirements := bls_simple_swu.equal

example {base} (c : Invocation base) :
    specification.stepBound c = 1882376 := by
  change pairedBound = 1882376
  decide +kernel

example {base} (c : Invocation base) :
    frame c.cpu = Crypto.HMACSHA256.stackRegion (c.cpu.sp) 2432 ∧
    output c.cpu = ⟨(c.cpu.readReg64 .x0), 192⟩ ∧
    parameter c.cpu = (BlsFp6Neg.readFp2 c.cpu.mem (c.cpu.readReg64 .x1)).values :=
  ⟨rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = (if (expected (parameter c.cpu)).isSome then 0#64 else 10#64) ∧
    (∀ p, expected (parameter c.cpu) = some p →
      ((BlsFp6Neg.readFp2 out.mem (c.cpu.readReg64 .x0)).values,
       (BlsFp6Neg.readFp2 out.mem ((c.cpu.readReg64 .x0) + 96#64)).values) = p) ∧
    (expected (parameter c.cpu) = none → ∀ p, (Region.mk (c.cpu.readReg64 .x0) 192).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.status, h.resultPoint, h.rejected⟩

example {base} (c : Invocation base) (out : Arm64.State) (h : specification.result c out) :
    out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧ out.sp = c.cpu.sp ∧
    Crypto.ARM64.Imported.nonvolatile out = Crypto.ARM64.Imported.nonvolatile c.cpu ∧
    out.vregs = c.cpu.vregs ∧ out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0 ∧
    ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
      ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p :=
  ⟨h.returned, h.live, h.abi.stack, h.abi.nonvolatile, h.abi.vectors, h.abi.fpsr, h.abi.threadPointer, h.frame⟩

end ARM64

namespace X86_64

example : Stateless.Equal (specification false).requirements := bls_simple_swu.equal
example : Stateless.Equal (specification true).requirements := ADX.bls_simple_swu.equal

variable {fast : Bool}

example {base} (c : Invocation fast base) :
    (specification fast).stepBound c = (if fast then 4122822 else 4133034) := by
  change pairedBound fast = (if fast then 4122822 else 4133034)
  cases fast <;> decide +kernel

example {base} (c : Invocation fast base) :
    frame c.cpu = Crypto.HMACSHA256.stackRegion (c.cpu.regs.get .rsp) 2360 ∧
    output c.cpu = ⟨(c.cpu.regs.get .rdi), 192⟩ ∧
    parameter c.cpu = (BlsFp6Neg.readFp2 (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rsi)).values :=
  ⟨rfl, rfl, rfl⟩

example {base} (c : Invocation fast base) (out : X86.Cpu) (h : (specification fast).result c out) :
    out.regs.get .rax = (if (expected (parameter c.cpu)).isSome then 0#64 else 10#64) ∧
    (∀ p, expected (parameter c.cpu) = some p →
      ((BlsFp6Neg.readFp2 (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rdi)).values,
       (BlsFp6Neg.readFp2 (Crypto.X86_64.byteView out.mem) ((c.cpu.regs.get .rdi) + 96#64)).values) = p) ∧
    (expected (parameter c.cpu) = none → ∀ p, (Region.mk (c.cpu.regs.get .rdi) 192).Contains p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨h.status, h.resultPoint, h.rejected⟩

example {base} (c : Invocation fast base) (out : X86.Cpu) (h : (specification fast).result c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.ms = none ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    ∀ p, (scope fast base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p :=
  ⟨h.returned, h.live, h.stack, h.saved, h.platform, h.frame⟩

end X86_64

namespace RISCV64

example : Stateless.Equal specification.requirements := bls_simple_swu.equal

example {base} (c : Resources base) :
    specification.stepBound c = 4247969 := by
  change pairedBound = 4247969
  decide +kernel

example {base} (c : Resources base) :
    frame c.cpu = Crypto.HMACSHA256.stackRegion (c.cpu.reg 2#5) 2544 ∧
    output c.cpu = ⟨(c.cpu.reg 10#5), 192⟩ ∧
    parameter c.cpu = (BlsFp6Neg.readFp2 c.cpu.mem (c.cpu.reg 11#5)).values :=
  ⟨rfl, rfl, rfl⟩

example {base} (c : Resources base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10#5 = (if (expected (parameter c.cpu)).isSome then 0#64 else 10#64) ∧
    (∀ p, expected (parameter c.cpu) = some p →
      ((BlsFp6Neg.readFp2 out.mem (c.cpu.reg 10#5)).values,
       (BlsFp6Neg.readFp2 out.mem ((c.cpu.reg 10#5) + 96#64)).values) = p) ∧
    (expected (parameter c.cpu) = none → ∀ p, (Region.mk (c.cpu.reg 10#5) 192).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.status, h.resultPoint, h.rejected⟩

example {base} (c : Resources base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
    ∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p :=
  ⟨h.returned, h.stack, h.fixed _ (by decide), h.fixed _ (by decide), h.saved, h.readonly⟩

end RISCV64

end Crypto.BlsSimpleSwu
