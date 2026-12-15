import Proofs.Secp256k1PointAdd

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Crypto.Baseline
open EthLib.Cryptography.Secp256k1 (Fp)
namespace Crypto.Secp256k1.PointAdd

private def product (x y : Fp) : Fp :=
  x * y * EthLib.Cryptography.Fin.inverse (⟨(2^256) % Fp.modulus, Nat.mod_lt _ (by decide)⟩ : Fp)

private def expected (p q : Point Montgomery) : Point Nat :=
  let x : Fp := ⟨p.x.raw.val, p.x.lt⟩
  let y : Fp := ⟨p.y.raw.val, p.y.lt⟩
  let z : Fp := ⟨p.z.raw.val, p.z.lt⟩
  let b : Fp := 21 * (⟨(2^256) % Fp.modulus, Nat.mod_lt _ (by decide)⟩ : Fp)
  let a : Fp := ⟨q.x.raw.val, q.x.lt⟩
  let d : Fp := ⟨q.y.raw.val, q.y.lt⟩
  let c : Fp := ⟨q.z.raw.val, q.z.lt⟩
  let xx := product x a
  let yy := product y d
  let zz := product z c
  let xy := product (x + y) (a + d) - (xx + yy)
  let yz := product (y + z) (d + c) - (yy + zz)
  let xz := product (x + z) (a + c) - (xx + zz)
  let h := yy + product b zz
  let l := yy - product b zz
  let t := xx + xx + xx
  ⟨(product xy l - product yz (product b xz)).val,
   (product l h + product (product b xz) t).val,
   (product h yz + product t xy).val⟩

private theorem roundtrip (x : Fp) : field (fromField x) = x := by
  apply Fin.ext
  exact fromField_val x

private theorem formula (p q : Point Montgomery) :
    ARM64.residues (reference p q) = expected p q := by
  simp only [ARM64.residues, reference, Montgomery.add, Montgomery.sub, Montgomery.mul,
    coefficient, roundtrip, fromField_val]
  rfl

namespace ARM64.secp256k1_point_add

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.sp = c.cpu.sp ∧
    out.pc = c.cpu.readReg64 .lr ∧
    readPoint out (c.cpu.readReg64 .x2) = expected c.input c.second :=
  ⟨h.success, h.stack, h.returns, h.output.trans (formula c.input c.second)⟩

end ARM64.secp256k1_point_add

namespace X86_64.secp256k1_point_add

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    pointAt out (c.cpu.regs.get .rdx) = expected c.input c.second :=
  ⟨h.invocation.success, h.invocation.stack, h.invocation.returns, h.invocation.value.trans (formula c.input c.second)⟩

end X86_64.secp256k1_point_add

namespace RISCV64.secp256k1_point_add

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10 = 0 ∧ out.reg 2 = c.cpu.reg 2 ∧
    out.pc = c.cpu.reg 1 ∧
    pointAt out (c.cpu.reg 12) = expected c.input c.second :=
  ⟨h.invocation.success, h.invocation.stack, h.invocation.returns, h.invocation.value.trans (formula c.input c.second)⟩

end RISCV64.secp256k1_point_add

end Crypto.Secp256k1.PointAdd
