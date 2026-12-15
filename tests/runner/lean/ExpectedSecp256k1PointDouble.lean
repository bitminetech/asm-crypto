import Proofs.Secp256k1PointDouble

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Crypto.Baseline
open EthLib.Cryptography.Secp256k1 (Fp)
namespace Crypto.Secp256k1.PointDouble

private def product (x y : Fp) : Fp :=
  x * y * EthLib.Cryptography.Fin.inverse (⟨(2^256) % Fp.modulus, Nat.mod_lt _ (by decide)⟩ : Fp)

private def expected (p : Point Montgomery) : Point Nat :=
  let x : Fp := ⟨p.x.raw.val, p.x.lt⟩
  let y : Fp := ⟨p.y.raw.val, p.y.lt⟩
  let z : Fp := ⟨p.z.raw.val, p.z.lt⟩
  let b : Fp := 21 * (⟨(2^256) % Fp.modulus, Nat.mod_lt _ (by decide)⟩ : Fp)
  let yy := product y y
  let two := yy + yy
  let four := two + two
  let eight := four + four
  let t := product b (product z z)
  let u := yy - (t + t + t)
  let h := product u (product x y)
  ⟨(h + h).val, (product t eight + product u (yy + t)).val, (product (product y z) eight).val⟩

private theorem roundtrip (x : Fp) : field (fromField x) = x := by
  apply Fin.ext
  exact fromField_val x

private theorem formula (p : Point Montgomery) :
    ARM64.residues (reference p) = expected p := by
  simp only [ARM64.residues, reference, Montgomery.add, Montgomery.sub, Montgomery.mul,
    coefficient, roundtrip, fromField_val]
  rfl

namespace ARM64.secp256k1_point_double

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.sp = c.cpu.sp ∧
    out.pc = c.cpu.readReg64 .lr ∧
    readPoint out (c.cpu.readReg64 .x1) = expected c.input :=
  ⟨h.success, h.stack, h.returns, h.output.trans (formula c.input)⟩

end ARM64.secp256k1_point_double

namespace X86_64.secp256k1_point_double

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    pointAt out (c.cpu.regs.get .rsi) = expected c.input :=
  ⟨h.invocation.success, h.invocation.stack, h.invocation.returns, h.invocation.value.trans (formula c.input)⟩

end X86_64.secp256k1_point_double

namespace RISCV64.secp256k1_point_double

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10 = 0 ∧ out.reg 2 = c.cpu.reg 2 ∧
    out.pc = c.cpu.reg 1 ∧
    pointAt out (c.cpu.reg 11) = expected c.input :=
  ⟨h.invocation.success, h.invocation.stack, h.invocation.returns, h.invocation.value.trans (formula c.input)⟩

end RISCV64.secp256k1_point_double

end Crypto.Secp256k1.PointDouble
