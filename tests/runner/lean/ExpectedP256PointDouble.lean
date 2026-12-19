import Proofs.P256PointDouble.EthLibBridge
import Proofs.P256PointDoubleEqual

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Crypto.Baseline

-- The environment can leave the borrowed state unchanged at every step.
private def quiet : AccessEvent := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

private theorem quiet_allowed (b : BorrowScope) : EnvironmentAccess b quiet :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

open EthLib.Cryptography.Secp256r1 (Montgomery)
namespace Crypto.P256.PointDouble

private def expected (p : Point Montgomery) : Point Nat :=
  let q := reference p
  ⟨q.x.raw.val, q.y.raw.val, q.z.raw.val⟩

example (p : Point Montgomery) (valid : validPoint p) :
    ethlibPoint (reference p) = ethlibPoint p + ethlibPoint p :=
  reference_eq_ethlib_double p valid

namespace ARM64.p256_point_double

example {base : Address} (c : Call base) : Nonempty (specification.Environment c) :=
  ⟨fun _ s => s, fun _ _ => quiet, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => quiet_allowed _⟩

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.sp = c.cpu.sp ∧
    out.pc = c.cpu.readReg64 .lr ∧
    readPoint out (c.cpu.readReg64 .x1) = expected c.input :=
  ⟨h.success, h.stack, h.returns, h.output⟩

end ARM64.p256_point_double

namespace X86_64.p256_point_double

example {base : Address} (c : Call base) : Nonempty (specification.Environment c) :=
  ⟨fun _ s => s.mem, fun _ _ => quiet, fun _ _ => KeepsBorrowed.refl _ _, fun _ _ => quiet_allowed _⟩

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    pointAt out (c.cpu.regs.get .rsi) = expected c.input :=
  ⟨h.invocation.success, h.invocation.stack, h.invocation.returns, h.invocation.value⟩

end X86_64.p256_point_double

namespace RISCV64.p256_point_double

open Crypto.RISCV64.SailPort

example {base : Address} (c : Call base)
    (machine : Machine) (board : ScalarBoard machine) (initial : StateAgrees machine c.cpu)
    (ram : ∀ p, (borrowScope base c.cpu).protected p → RAMWindow p 1) :
    Nonempty (specification.Environment c) :=
  ⟨⟨fun _ s => s.mem, fun _ _ _ _ => rfl⟩, ram, fun _ _ => quiet, fun _ _ => quiet_allowed _,
    machine, board, initial⟩

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10 = 0 ∧ out.reg 2 = c.cpu.reg 2 ∧
    out.pc = c.cpu.reg 1 ∧
    pointAt out (c.cpu.reg 11) = expected c.input :=
  ⟨h.invocation.success, h.invocation.stack, h.invocation.returns, h.invocation.value⟩

end RISCV64.p256_point_double

end Crypto.P256.PointDouble
