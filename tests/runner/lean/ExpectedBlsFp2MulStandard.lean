import Proofs.BlsFp2MulStandardEqual

open Crypto.Baseline
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Mul (coeffs)
open Crypto.BlsFp2MulFpStandard (decode)

namespace Crypto.BlsFp2MulStandard

private theorem numerical (a b out : Coefficients) (ha : a.canonical) (hb : b.canonical)
    (eq : out.values = ethlibReference a.bytes b.bytes) :
    out.canonical ∧ decode out.values = multiplyDecoded (decode a.values) (decode b.values) := by
  have canonical := canonical_ethlib a.bytes b.bytes
  rw [← eq] at canonical
  refine ⟨canonical, ?_⟩
  rw [eq]
  simpa only [Coefficients.bytes, Coefficients.values, Crypto.BlsFpNeg.ofLE_words] using
    decoded_ethlib a.bytes b.bytes
      (by simpa only [Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using ha.1)
      (by simpa only [Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using ha.2)
      (by simpa only [Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using hb.1)
      (by simpa only [Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using hb.2)

namespace ARM64

open Crypto.ARM64.Imported (ModeledCPUABI InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul.ARM64 (values)
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal bls_fp2_mul.requirements := bls_fp2_mul.equal

example {base} (c : Invocation base) :
    (left c.cpu).base = c.cpu.readReg64 .x0 ∧ (right c.cpu).base = c.cpu.readReg64 .x1 ∧
    (result c.cpu).base = c.cpu.readReg64 .x2 ∧
    (left c.cpu).bytes = 96 ∧ (right c.cpu).bytes = 96 ∧ (result c.cpu).bytes = 96 ∧
    (stackRegion c.cpu).base = c.cpu.sp - 384#64 ∧ (stackRegion c.cpu).bytes = 384 ∧
    (result c.cpu).Disjoint (left c.cpu) ∧ (result c.cpu).Disjoint (right c.cpu) ∧
    specification.stepBound c = 1180 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, c.leftAlias, c.rightAlias, rfl⟩

example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    let a := c.cpu.readReg64 .x0
    let b := c.cpu.readReg64 .x1
    let dst := c.cpu.readReg64 .x2
    values out.mem dst = ethlibReference (encoded c.cpu.mem a) (encoded c.cpu.mem b) ∧
    (values out.mem dst).1 < Crypto.BlsFpNeg.modulus ∧
    (values out.mem dst).2 < Crypto.BlsFpNeg.modulus ∧
    decode (values out.mem dst) = multiplyDecoded (decode (values c.cpu.mem a)) (decode (values c.cpu.mem b)) ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧
    ModeledCPUABI c.cpu out ∧ out.readReg64 .x18 = c.cpu.readReg64 .x18 :=
  ⟨r.answer, r.canonical.1, r.canonical.2, r.decoded, r.status, r.returns, r.abi,
    r.abi.x18_to_x30 ⟨18, by decide⟩ (by decide)⟩

example {base} (c : Invocation base) (env : c.Environment) trace out (fpcr : BitVec 32)
    (run : specification.scheduled c env trace out) :
    FramedSchedule base env framedStep (framedAmbient env) 0 ⟨c.cpu, fpcr⟩ trace ⟨out, fpcr⟩ ∧
    ∃ serial, LinkedExecution (oneImage base) c.cpu trace serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p :=
  ⟨run.2.1 fpcr, run.2.2⟩

end ARM64

namespace X86_64

open Crypto.X86_64 (byteView platformState savedReg)

example : Stateless.Equal (bls_fp2_mul.requirements false) := bls_fp2_mul.baseline
example : Stateless.Equal (bls_fp2_mul.requirements true) := bls_fp2_mul.accelerated

example {sha base} (c : Resources sha base) :
    (leftRegion c.cpu).base = c.cpu.regs.get .rdi ∧ (rightRegion c.cpu).base = c.cpu.regs.get .rsi ∧
    (outputRegion c.cpu).base = c.cpu.regs.get .rdx ∧ (leftRegion c.cpu).bytes = 96 ∧
    (rightRegion c.cpu).bytes = 96 ∧ (outputRegion c.cpu).bytes = 96 ∧
    (stackRegion c.cpu).base = c.cpu.regs.get .rsp - 312#64 ∧ (stackRegion c.cpu).bytes = 312 ∧
    (linkRegion c.cpu).bytes = 8 ∧ (outputRegion c.cpu).Disjoint (leftRegion c.cpu) ∧
    (outputRegion c.cpu).Disjoint (rightRegion c.cpu) ∧
    (specification sha).stepBound c = if sha then 1465 else 2131 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, c.outputLeft, c.outputRight, ?_⟩
  change traceCount sha = if sha then 1465 else 2131
  cases sha <;> decide +kernel

example {sha base} (c : Resources sha base) (out : X86.Cpu) (r : (specification sha).result c out) :
    let a := coeffs (byteView c.cpu.mem) (c.cpu.regs.get .rdi)
    let b := coeffs (byteView c.cpu.mem) (c.cpu.regs.get .rsi)
    let dst := coeffs (byteView out.mem) (c.cpu.regs.get .rdx)
    dst.values = ethlibReference a.bytes b.bytes ∧ dst.canonical ∧
    decode dst.values = multiplyDecoded (decode a.values) (decode b.values) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu :=
  ⟨r.value, (numerical _ _ _ c.leftCanonical c.rightCanonical r.value).1,
    (numerical _ _ _ c.leftCanonical c.rightCanonical r.value).2, r.status, r.returns, r.stack, r.saved, r.platform⟩

example {sha base} (c : Resources sha base) (env : c.Environment) trace out
    (run : (specification sha).scheduled c env trace out) :
    Crypto.X86_64.Linked.LinkedSchedule (family sha c.cpu.rip) c.authority env 0 c.cpu trace out ∧
    ∃ serial, Path sha c.cpu c.authority c.cpu trace serial ∧
      ∀ p, ¬(parameters sha c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p :=
  run

end X86_64

namespace RISCV64

open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example : Stateless.Equal bls_fp2_mul.requirements := bls_fp2_mul.equal

example {base} (c : Resources base) :
    (leftInput c.cpu).base = c.cpu.reg 10#5 ∧ (rightInput c.cpu).base = c.cpu.reg 11#5 ∧
    (destination c.cpu).base = c.cpu.reg 12#5 ∧ (leftInput c.cpu).bytes = 96 ∧
    (rightInput c.cpu).bytes = 96 ∧ (destination c.cpu).bytes = 96 ∧
    (stack c.cpu).base = c.cpu.reg 2#5 - 304#64 ∧ (stack c.cpu).bytes = 304 ∧
    (destination c.cpu).Disjoint (leftInput c.cpu) ∧ (destination c.cpu).Disjoint (rightInput c.cpu) ∧
    sailTransfer.specification.stepBound c = 3072 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, c.outputLeft, c.outputRight,
    by change traceCount = 3072; decide +kernel⟩

example {base} (c : Resources base) (out : Crypto.RISCV64.CPU × Machine)
    (r : sailTransfer.specification.result c out) :
    let a := coeffs c.cpu.mem (c.cpu.reg 10#5)
    let b := coeffs c.cpu.mem (c.cpu.reg 11#5)
    let dst := coeffs out.1.mem (c.cpu.reg 12#5)
    dst.values = ethlibReference a.bytes b.bytes ∧ dst.canonical ∧
    decode dst.values = multiplyDecoded (decode a.values) (decode b.values) ∧
    out.1.reg 10#5 = 0#64 ∧ out.1.pc = c.cpu.reg 1#5 ∧ out.1.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.1.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    out.1.reg 3#5 = c.cpu.reg 3#5 ∧ out.1.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨r.value, (numerical _ _ _ c.leftCanonical c.rightCanonical r.value).1,
    (numerical _ _ _ c.leftCanonical c.rightCanonical r.value).2, r.status, r.returns, r.stack, r.saved, r.platform⟩

example {base} (c : Resources base) (env : SailEnvironment c) trace (out : Crypto.RISCV64.CPU × Machine)
    (run : sailTransfer.specification.scheduled c env trace out) :
    SailRun env.legacy.schedule 0 env.machine c.cpu trace out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 ∧ SerialFrame c trace :=
  run.2

end RISCV64
end Crypto.BlsFp2MulStandard
