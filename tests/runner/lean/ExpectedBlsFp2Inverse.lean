import Proofs.BlsFp2InverseEqual

open Crypto.Baseline
open Crypto.BlsFp2Mul (coeffs)
open Crypto.BlsFp6Mul (fromFp2 toFp2)
open Crypto.BlsFp2MulFpStandard (decode)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography (Fp2)

namespace Crypto.BlsFp2Inverse

private theorem decoded_and_canonical (a b : Crypto.BlsFp2Add.Coefficients)
    (input : a.canonical) (answer : b.values = reference a.bytes) :
    b.canonical ∧ decode b.values = inverseDecoded (decode a.values) := by
  have bounded := reference_canonical a.bytes
  rw [← answer] at bounded
  refine ⟨bounded, ?_⟩
  rw [answer, decoded_reference]
  · simp only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFp2Add.Coefficients.values,
      Crypto.BlsFpNeg.ofLE_words]
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using input.1
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using input.2

namespace ARM64

open Crypto.ARM64.Imported (ModeledCPUABI)
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal bls_fp2_inverse.requirements := bls_fp2_inverse.equal

example {base} (c : Invocation base) :
    (layout c.cpu).input = c.cpu.readReg64 .x0 ∧ (layout c.cpu).output = c.cpu.readReg64 .x1 ∧
    (inputArea (layout c.cpu)).bytes = 96 ∧ (outputArea (layout c.cpu)).bytes = 96 ∧
    (frame c.cpu).base = c.cpu.sp - 1168#64 ∧ (frame c.cpu).bytes = 1168 ∧ specification.stepBound c = 232794 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by change instructionBound = 232794; decide +kernel⟩

example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    let a := coeffs c.cpu.mem (c.cpu.readReg64 .x0)
    let b := coeffs out.mem (c.cpu.readReg64 .x1)
    b.values = fromFp2 (Fp2.inverse (toFp2 a.values)) ∧
    b.canonical ∧ decode b.values = inverseDecoded (decode a.values) ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu out ∧
    out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.sp = c.cpu.sp ∧
    out.vregs = c.cpu.vregs ∧ out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0 := by
  have ⟨can, meaning⟩ := decoded_and_canonical _ _ c.canonical r.value
  have result := r.value
  simp only [outputValue, inputValue, layout, reference, Crypto.BlsFp2Add.Coefficients.bytes,
    Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFpNeg.ofLE_words] at result
  exact ⟨result, can, meaning, r.code, r.returns, r.abi, r.abi.x18_to_x30 ⟨18, by decide⟩ (by decide),
    r.abi.stack, r.abi.vectors, r.abi.fpsr, r.abi.threadPointer⟩

example {base} (c : Invocation base) (env : c.Environment) trace out (fpcr : BitVec 32)
    (run : specification.scheduled c env trace out) :
    FramedSchedule base env framedStep (framedAmbient env) 0 ⟨c.cpu, fpcr⟩ trace ⟨out, fpcr⟩ ∧
    ∃ serial, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu trace serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p :=
  ⟨run.2.1 fpcr, run.2.2⟩

end ARM64
namespace RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort

example : Stateless.Equal bls_fp2_inverse.requirements := bls_fp2_inverse.equal

example {base : Addr} (c : Resources base) :
    (layout c.cpu).input = c.cpu.reg 10#5 ∧ (layout c.cpu).output = c.cpu.reg 11#5 ∧
    (inputArea (layout c.cpu)).bytes = 96 ∧ (outputArea (layout c.cpu)).bytes = 96 ∧
    (frame c.cpu).base = c.cpu.reg 2#5 - 1248#64 ∧ (frame c.cpu).bytes = 1248 ∧
    specification.stepBound c = 503552 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by change instructionBound = 503552; decide +kernel⟩

example {base : Addr} (c : Resources base) (out : CPU) (r : specification.result c out) :
    let a := coefficients c.cpu.mem (c.cpu.reg 10#5)
    let b := coefficients out.mem (c.cpu.reg 11#5)
    b.values = fromFp2 (Fp2.inverse (toFp2 a.values)) ∧
    b.canonical ∧ decode b.values = inverseDecoded (decode a.values) ∧
    out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 1#5 = c.cpu.reg 1#5 ∧
    (∀ i ∈ ([3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List (BitVec 5)),
      out.reg i = c.cpu.reg i) := by
  have source : (coefficients c.cpu.mem (c.cpu.reg 10#5)).canonical := c.inputReduced
  have value : (coefficients out.mem (c.cpu.reg 11#5)).values = reference (coefficients c.cpu.mem (c.cpu.reg 10#5)).bytes := r.value
  have ⟨can, meaning⟩ := decoded_and_canonical _ _ source value
  have result := r.value
  simp only [outputValue, inputValue, layout, reference, Crypto.BlsFp2Add.Coefficients.bytes,
    Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFpNeg.ofLE_words] at result
  exact ⟨result, can, meaning, r.status, r.returns, r.stack, r.link, r.kept⟩

example {base : Addr} (c : Resources base) (env : c.Environment) (trace : List (List Access)) (out : CPU)
    (run : specification.scheduled c env trace out) :
    (∃ final, SailPath env.schedule base 0 env.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    ∃ serial, FullPath base c.cpu trace serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p :=
  run

end RISCV64
namespace X86_64

open X86
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsFp2Square.X86_64 (readCoefficients)

example : Stateless.Equal Baseline.bls_fp2_inverse.requirements := Baseline.bls_fp2_inverse.equal
example : Stateless.Equal Accelerated.bls_fp2_inverse.requirements := Accelerated.bls_fp2_inverse.equal

example {fast : Bool} {base : Val} (c : Resources fast base) :
    (layout c.cpu).input = c.cpu.regs.get .rdi ∧ (layout c.cpu).output = c.cpu.regs.get .rsi ∧
    (inputArea (layout c.cpu)).bytes = 96 ∧ (outputArea (layout c.cpu)).bytes = 96 ∧
    (frame c.cpu).base = c.cpu.regs.get .rsp - 1160#64 ∧ (frame c.cpu).bytes = 1160 ∧
    (specification fast).stepBound c = (if fast then 501708 else 502596) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by
    change instructionBound fast = _
    cases fast <;> decide +kernel⟩

example {fast : Bool} {base : Val} (c : Resources fast base) (out : Cpu)
    (r : (specification fast).result c out) :
    let a := readCoefficients c.cpu.mem (c.cpu.regs.get .rdi)
    let b := readCoefficients out.mem (c.cpu.regs.get .rsi)
    b.values = fromFp2 (Fp2.inverse (toFp2 a.values)) ∧
    b.canonical ∧ decode b.values = inverseDecoded (decode a.values) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧ out.ms = none := by
  have ⟨can, meaning⟩ := decoded_and_canonical _ _ c.canonical r.value
  have result := r.value
  simp only [outputValue, inputValue, layout, reference, Crypto.BlsFp2Add.Coefficients.bytes,
    Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFpNeg.ofLE_words] at result
  exact ⟨result, can, meaning, r.status, r.returns, r.stack, r.saved, r.platform, r.live⟩

example {fast : Bool} {base : Val} (c : Resources fast base) (env : c.Environment) (trace : List Event)
    (out : Cpu) (run : (specification fast).scheduled c env trace out) :
    LinkedSchedule (family fast base) c.authority env 0 c.cpu trace out ∧
    ∃ serial, LinkedReplay (family fast base) c.authority c.cpu trace serial ∧
      ∀ p, ¬(scope fast base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p :=
  run

end X86_64
end Crypto.BlsFp2Inverse
