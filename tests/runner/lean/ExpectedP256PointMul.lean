import Proofs.P256PointMul.EthLibBridge
import Proofs.P256PointMulEqual

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Crypto.Baseline

-- The environment can leave the borrowed state unchanged at every step.
private def quiet : AccessEvent := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

private theorem quiet_allowed (b : BorrowScope) : EnvironmentAccess b quiet :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

namespace Crypto.P256.PointMul

private def expected (scalar : Nat) (base : Point) : PointAdd.Point Nat :=
  let q := reference scalar base
  ⟨q.x.raw.val, q.y.raw.val, q.z.raw.val⟩

example (scalar : Nat) (base : Point) (hb : PointAdd.validPoint base) (hs : scalar < 2^256) :
    PointAdd.ethlibPoint (reference scalar base) =
      EthLib.Cryptography.Secp256r1.Point.mulBits 256 scalar (PointAdd.ethlibPoint base) :=
  reference_eq_ethlib_mulBits scalar base hb hs

namespace ARM64.p256_point_mul

example {base : Address} (c : Call base) : Nonempty (specification.Environment c) :=
  ⟨fun _ s => s, fun _ _ => quiet, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => quiet_allowed _⟩

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.sp = c.cpu.sp ∧
    out.pc = c.cpu.readReg64 .lr ∧
    PointAdd.ARM64.readPoint out (c.cpu.readReg64 .x2) =
      expected (Crypto.P256.ModAdd.ARM64.readLimbs c.cpu.mem (c.cpu.readReg64 .x1)).value c.input :=
  ⟨h.success, h.stack, h.returns, h.output⟩

end ARM64.p256_point_mul

namespace X86_64.p256_point_mul

example {base : Address} (c : Call base) : Nonempty (specification.Environment c) :=
  ⟨fun _ s => s.mem, fun _ _ => quiet, fun _ _ => KeepsBorrowed.refl _ _, fun _ _ => quiet_allowed _⟩

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    PointAdd.X86_64.pointAt out (c.cpu.regs.get .rdx) =
      expected (Crypto.P256.ModAdd.ARM64.readLimbs (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rsi)).value c.point :=
  ⟨h.success, h.stack, h.returns, h.value⟩

end X86_64.p256_point_mul

namespace RISCV64.p256_point_mul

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
    PointAdd.RISCV64.pointAt out (c.cpu.reg 12) =
      expected (Crypto.P256.ModAdd.RISCV64.readLimbs c.cpu.mem (c.cpu.reg 11)).value c.point :=
  ⟨h.success, h.stack, h.pc, h.value⟩

end RISCV64.p256_point_mul

end Crypto.P256.PointMul
