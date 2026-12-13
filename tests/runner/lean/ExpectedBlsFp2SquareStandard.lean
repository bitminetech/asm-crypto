import Proofs.BlsFp2SquareStandardEqual

open Crypto.Baseline
open Crypto.BlsFp2Mul (coeffs)
open Crypto.BlsFp6Mul (fromFp2 toFp2)
open Crypto.BlsFp2MulFpStandard (decode)
open EthLib.Base.ByteOrder (ofLE)

namespace Crypto.BlsFp2SquareStandard

private theorem decoded_and_canonical (a b : Crypto.BlsFp2Add.Coefficients)
    (input : a.canonical) (square : b.values = ethlibReference a.bytes) :
    b.canonical ∧ decode b.values = squareDecoded (decode a.values) := by
  have canonical := canonical_ethlib a.bytes
  rw [← square] at canonical
  refine ⟨canonical, ?_⟩
  rw [square, decoded_ethlib]
  · simp only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFp2Add.Coefficients.values,
      Crypto.BlsFpNeg.ofLE_words]
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using input.1
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using input.2

namespace ARM64

open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal bls_fp2_square.requirements := bls_fp2_square.equal

example {base} (c : LocalInvocation base) :
    (layout c.cpu).input = c.cpu.readReg64 .x0 ∧ (layout c.cpu).output = c.cpu.readReg64 .x1 ∧
    (stack c.cpu).base = c.cpu.sp - 320#64 ∧ (stack c.cpu).bytes = 320 ∧ specification.stepBound c = 1066 :=
  ⟨rfl, rfl, rfl, rfl, by change stepCount = 1066; decide +kernel⟩

example {base} (c : LocalInvocation base) (out : Arm64.State) (r : specification.result c out) :
    let a := coeffs c.cpu.mem (c.cpu.readReg64 .x0)
    let b := coeffs out.mem (c.cpu.readReg64 .x1)
    b.values = fromFp2 (toFp2 a.values * toFp2 a.values) ∧
    b.canonical ∧ decode b.values = squareDecoded (decode a.values) ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)) ∧
    out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0 := by
  have ⟨can, meaning⟩ := decoded_and_canonical _ _ c.inputCanonical r.value
  have value := r.value
  simp only [ethlibReference, Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFp2Add.Coefficients.values,
    Crypto.BlsFpNeg.ofLE_words] at value
  exact ⟨value, can, meaning, r.status, r.returns, r.stack, r.saved, r.platform.regs 18#5 (by decide),
    r.platform.vectors, r.platform.fpsr, r.platform.threadPointer⟩

example {base} (c : LocalInvocation base) (env : c.Environment) trace out (fpcr : BitVec 32)
    (run : specification.scheduled c env trace out) :
    FramedSchedule base env framedStep (framedAmbient env) 0 ⟨c.cpu, fpcr⟩ trace ⟨out, fpcr⟩ ∧
    ∃ serial, Path base c.cpu trace serial ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p :=
  ⟨run.2.1 fpcr, run.2.2⟩

end ARM64

namespace X86_64

open Crypto.X86_64 (byteView platformState savedReg)

example : Stateless.Equal (bls_fp2_square.requirements false) := bls_fp2_square.baseline
example : Stateless.Equal (bls_fp2_square.requirements true) := bls_fp2_square.accelerated

example {sha base} (c : Resources sha base) :
    (inputRegion c.cpu).base = c.cpu.regs.get .rdi ∧
    (outputRegion c.cpu).base = c.cpu.regs.get .rsi ∧
    (inputRegion c.cpu).bytes = 96 ∧ (outputRegion c.cpu).bytes = 96 ∧
    (stackRegion c.cpu).base = c.cpu.regs.get .rsp - 312#64 ∧ (stackRegion c.cpu).bytes = 312 ∧
    (linkRegion c.cpu).bytes = 8 ∧ (specification sha).stepBound c = if sha then 956 else 1400 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change traceCount sha = if sha then 956 else 1400
  cases sha <;> decide +kernel

example {sha base} (c : Resources sha base) (out : X86.Cpu) (r : (specification sha).result c out) :
    let a := coeffs (byteView c.cpu.mem) (c.cpu.regs.get .rdi)
    let b := coeffs (byteView out.mem) (c.cpu.regs.get .rsi)
    b.values = fromFp2 (toFp2 a.values * toFp2 a.values) ∧
    b.canonical ∧ decode b.values = squareDecoded (decode a.values) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu := by
  have ⟨can, meaning⟩ := decoded_and_canonical _ _ c.inputCanonical r.value
  have value := r.value
  simp only [ethlibReference, Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFp2Add.Coefficients.values,
    Crypto.BlsFpNeg.ofLE_words] at value
  exact ⟨value, can, meaning, r.status, r.returns, r.stack, r.saved, r.platform⟩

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

example : Stateless.Equal bls_fp2_square.requirements := bls_fp2_square.equal

example {base} (c : Resources base) :
    (input c.cpu).base = c.cpu.reg 10#5 ∧ (destination c.cpu).base = c.cpu.reg 11#5 ∧
    (input c.cpu).bytes = 96 ∧ (destination c.cpu).bytes = 96 ∧
    (stack c.cpu).base = c.cpu.reg 2#5 - 384#64 ∧ (stack c.cpu).bytes = 384 ∧
    sailTransfer.specification.stepBound c = 2056 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by change traceCount = 2056; decide +kernel⟩

example {base} (c : Resources base) (out : Crypto.RISCV64.CPU × Machine)
    (r : sailTransfer.specification.result c out) :
    let a := coeffs c.cpu.mem (c.cpu.reg 10#5)
    let b := coeffs out.1.mem (c.cpu.reg 11#5)
    b.values = fromFp2 (toFp2 a.values * toFp2 a.values) ∧
    b.canonical ∧ decode b.values = squareDecoded (decode a.values) ∧
    out.1.reg 10#5 = 0#64 ∧ out.1.pc = c.cpu.reg 1#5 ∧ out.1.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.1.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    out.1.reg 3#5 = c.cpu.reg 3#5 ∧ out.1.reg 4#5 = c.cpu.reg 4#5 := by
  have ⟨can, meaning⟩ := decoded_and_canonical _ _ c.inputCanonical r.value
  have value := r.value
  simp only [ethlibReference, Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFp2Add.Coefficients.values,
    Crypto.BlsFpNeg.ofLE_words] at value
  exact ⟨value, can, meaning, r.status, r.returns, r.stack, r.saved, r.platform⟩

example {base} (c : Resources base) (env : SailEnvironment c) trace (out : Crypto.RISCV64.CPU × Machine)
    (run : sailTransfer.specification.scheduled c env trace out) :
    SailRun env.legacy.schedule 0 env.machine c.cpu trace out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 ∧ SerialFrame c trace :=
  run.2

end RISCV64
end Crypto.BlsFp2SquareStandard
