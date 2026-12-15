import Proofs.Secp256k1PointMul

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Crypto.Baseline
open EthLib.Cryptography.Secp256k1 (Fp)
namespace Crypto.Secp256k1.PointMul

private def product (x y : Fp) : Fp :=
  x * y * EthLib.Cryptography.Fin.inverse (⟨(2^256) % Fp.modulus, Nat.mod_lt _ (by decide)⟩ : Fp)

private abbrev Triple := PointAdd.Point Fp

private def raw (p : Point) : Triple :=
  ⟨PointAdd.field p.x, PointAdd.field p.y, PointAdd.field p.z⟩

private def radix : Fp := ⟨(2^256) % Fp.modulus, Nat.mod_lt _ (by decide)⟩

private def sum (p q : Triple) : Triple :=
  let x := p.x
  let y := p.y
  let z := p.z
  let a := q.x
  let d := q.y
  let c := q.z
  let b := 21 * radix
  let xx := product x a
  let yy := product y d
  let zz := product z c
  let xy := product (x + y) (a + d) - (xx + yy)
  let yz := product (y + z) (d + c) - (yy + zz)
  let xz := product (x + z) (a + c) - (xx + zz)
  let h := yy + product b zz
  let l := yy - product b zz
  let t := xx + xx + xx
  ⟨(product xy l - product yz (product b xz)),
   (product l h + product (product b xz) t),
   (product h yz + product t xy)⟩

private def twice (p : Triple) : Triple :=
  let x := p.x
  let y := p.y
  let z := p.z
  let b := 21 * radix
  let yy := product y y
  let two := yy + yy
  let four := two + two
  let eight := four + four
  let t := product b (product z z)
  let u := yy - (t + t + t)
  let h := product u (product x y)
  ⟨(h + h), (product t eight + product u (yy + t)), (product (product y z) eight)⟩

private def calculate (k : Nat) (p : Triple) : Nat → Triple → Triple
  | 0, acc => acc
  | n+1, acc =>
    let d := twice acc
    calculate k p n (if k.testBit n then sum d p else d)

private def expected (k : Nat) (p : Point) : PointAdd.Point Nat :=
  let q := calculate k (raw p) 256 ⟨0, radix, 0⟩
  ⟨q.x.val, q.y.val, q.z.val⟩

private theorem field_roundtrip (a : Fp) : PointAdd.field (PointAdd.fromField a) = a := by
  apply Fin.ext
  exact PointAdd.fromField_val a

private theorem add_ok (x y : Point) : raw (PointAdd.reference x y) = sum (raw x) (raw y) := by
  simp only [raw, PointAdd.reference, PointAdd.Montgomery.add, PointAdd.Montgomery.sub,
    PointAdd.Montgomery.mul, PointAdd.coefficient, field_roundtrip]
  rfl

private theorem double_ok (x : Point) : raw (double x) = twice (raw x) := by
  simp only [raw, double, PointDouble.reference, PointDouble.Montgomery.add, PointDouble.Montgomery.sub,
    PointDouble.Montgomery.mul, PointDouble.coefficient,
    show PointDouble.field = PointAdd.field from rfl, show PointDouble.fromField = PointAdd.fromField from rfl,
    field_roundtrip]
  rfl

private theorem calculate_ok (k : Nat) (p : Point) (n : Nat) (acc : Point) :
    raw (run k p n acc) = calculate k (raw p) n (raw acc) := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [run, ih, calculate, round]
    split <;> simp only [add_ok, double_ok]

private theorem formula (k : Nat) (p : Point) :
    PointAdd.ARM64.residues (reference k p) = expected k p := by
  have init : raw infinity = ⟨0, radix, 0⟩ := by
    simp only [raw, infinity, PointAdd.field, PointAdd.ofResidue, PointAffine.ofResidue]
    rfl
  have h := calculate_ok k p 256 infinity
  rw [init] at h
  exact congrArg (fun a : Triple => PointAdd.Point.mk a.x.val a.y.val a.z.val) h

namespace ARM64.secp256k1_point_mul

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.sp = c.cpu.sp ∧
    out.pc = c.cpu.readReg64 .lr ∧
    PointAdd.ARM64.readPoint out (c.cpu.readReg64 .x2) =
      expected (Crypto.P256.ModAdd.ARM64.readLimbs c.cpu.mem (c.cpu.readReg64 .x1)).value c.input :=
  ⟨h.success, h.stack, h.returns, h.output.trans (formula _ c.input)⟩

end ARM64.secp256k1_point_mul

namespace X86_64.secp256k1_point_mul

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    PointAdd.X86_64.pointAt out (c.cpu.regs.get .rdx) =
      expected (Crypto.P256.ModAdd.ARM64.readLimbs (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rsi)).value c.point :=
  ⟨h.success, h.stack, h.returns, h.value.trans (formula _ c.point)⟩

end X86_64.secp256k1_point_mul

namespace RISCV64.secp256k1_point_mul

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10 = 0 ∧ out.reg 2 = c.cpu.reg 2 ∧
    out.pc = c.cpu.reg 1 ∧
    PointAdd.RISCV64.pointAt out (c.cpu.reg 12) =
      expected (Crypto.P256.ModAdd.RISCV64.readLimbs c.cpu.mem (c.cpu.reg 11)).value c.point :=
  ⟨h.success, h.stack, h.pc, h.value.trans (formula _ c.point)⟩

end RISCV64.secp256k1_point_mul

end Crypto.Secp256k1.PointMul
