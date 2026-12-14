import Proofs.BlsFp2SqrtEqual

open Crypto.Baseline
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (toFp2 fromFp2)
open Crypto.BlsFp2Add (Coefficients)
open EthLib.Cryptography (Fp2)

namespace Crypto.BlsFp2Sqrt

private def expected (a : Coefficients) :=
  Fp2.sqrt (toFp2 a.values)

private theorem direct (a : Coefficients) : reference a.bytes = (expected a).map fromFp2 := by
  simp only [expected, reference, Coefficients.bytes, Coefficients.values, BlsFpNeg.ofLE_words]

private theorem decoded_root (b : Coefficients) (z : EthLib.Cryptography.Bls.Fp2)
    (h : b.values = fromFp2 z) : b.canonical ∧ toFp2 b.values = z := by
  change (b.values.1 < BlsFpNeg.modulus ∧ b.values.2 < BlsFpNeg.modulus) ∧ toFp2 b.values = z
  rw [h]
  exact ⟨⟨BlsFpSqrt.fromFp_canonical _, BlsFpSqrt.fromFp_canonical _⟩,
    by simp only [toFp2, fromFp2, roundtrip]⟩

namespace ARM64

open Crypto.ARM64.Imported (ModeledCPUABI)
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal bls_fp2_sqrt.requirements := bls_fp2_sqrt.equal

example {base : Address} (c : Invocation base) :
    (inputArea c.cpu).base = c.cpu.readReg64 .x0 ∧ (outputArea c.cpu).base = c.cpu.readReg64 .x1 ∧
    (inputArea c.cpu).bytes = 96 ∧ (outputArea c.cpu).bytes = 96 ∧
    (outputArea c.cpu).Disjoint (inputArea c.cpu) ∧
    (frame c.cpu).base = c.cpu.sp - 1328#64 ∧ (frame c.cpu).bytes = 1328 ∧
    specification.stepBound c = 700000 :=
  ⟨rfl, rfl, rfl, rfl, c.outputInput, rfl, rfl, rfl⟩

example {base : Address} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    let a := readFp2 c.cpu.mem (c.cpu.readReg64 .x0)
    let b := readFp2 out.mem (c.cpu.readReg64 .x1)
    out.readReg64 .x0 = (if (expected a).isSome then 0#64 else 10#64) ∧
    (∀ z, expected a = some z → b.values = fromFp2 z ∧ b.canonical ∧ toFp2 b.values = z) ∧
    (expected a = none → ∀ p, (outputArea c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) ∧
    out.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu out ∧
    out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.sp = c.cpu.sp ∧
    out.vregs = c.cpu.vregs ∧ out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0 := by
  intro a b
  have input : inputValue c.cpu = a.bytes := by
    rfl
  have ref := congrArg reference input |>.trans (direct a)
  have ok : accepted c.cpu = (expected a).isSome := by
    unfold accepted
    rw [ref, Option.isSome_map]
  refine ⟨r.status.trans (by rw [ok]), ?_, ?_, r.returns, r.abi,
    r.abi.x18_to_x30 ⟨18, by decide⟩ (by decide), r.abi.stack, r.abi.vectors, r.abi.fpsr, r.abi.threadPointer⟩
  · intro z hz
    have result : b.values = fromFp2 z := r.value _ (by rw [ref, hz]; rfl)
    exact ⟨result, decoded_root b z result⟩
  · intro no
    exact r.failure (by rw [ref, no]; rfl)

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

example : Stateless.Equal bls_fp2_sqrt.requirements := bls_fp2_sqrt.equal

example {base : Addr} (c : Resources base) :
    (inputArea c.cpu).base = c.cpu.reg 10 ∧ (outputArea c.cpu).base = c.cpu.reg 11 ∧
    (inputArea c.cpu).bytes = 96 ∧ (outputArea c.cpu).bytes = 96 ∧
    (outputArea c.cpu).Disjoint (inputArea c.cpu) ∧
    (frame c.cpu).base = c.cpu.reg 2 - 1424#64 ∧ (frame c.cpu).bytes = 1424 ∧
    specification.stepBound c = 1600000 :=
  ⟨rfl, rfl, rfl, rfl, c.outputInput, rfl, rfl, rfl⟩

example {base : Addr} (c : Resources base) (out : CPU) (r : specification.result c out) :
    let a := readFp2 c.cpu.mem (c.cpu.reg 10)
    let b := readFp2 out.mem (c.cpu.reg 11)
    out.reg 10 = (if (expected a).isSome then 0#64 else 10#64) ∧
    (∀ z, expected a = some z → b.values = fromFp2 z ∧ b.canonical ∧ toFp2 b.values = z) ∧
    (expected a = none → ∀ p, (outputArea c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) ∧
    out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
    (∀ i, i = 3#5 ∨ i = 4#5 → out.reg i = c.cpu.reg i) := by
  intro a b
  have input : inputValue c.cpu = a.bytes := by
    rfl
  have ref := congrArg reference input |>.trans (direct a)
  have ok : accepted c.cpu = (expected a).isSome := by
    unfold accepted
    rw [ref, Option.isSome_map]
  refine ⟨r.status.trans (by rw [ok]), ?_, ?_, r.pc, r.stack, r.saved, r.platform⟩
  · intro z hz
    have result : b.values = fromFp2 z := r.value _ (by rw [ref, hz]; rfl)
    exact ⟨result, decoded_root b z result⟩
  · intro no
    exact r.failure (by rw [ok, no]; rfl)

example {base : Addr} (c : Resources base) (env : c.Environment) (trace : List (List Access)) (out : CPU)
    (run : specification.scheduled c env trace out) :
    (∃ final, SailPath env.memory base 0 env.machine c.cpu trace final out ∧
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

example : Stateless.Equal Baseline.bls_fp2_sqrt.requirements := Baseline.bls_fp2_sqrt.equal
example : Stateless.Equal Accelerated.bls_fp2_sqrt.requirements := Accelerated.bls_fp2_sqrt.equal

variable [build : SqrtBuild]

example {base : Val} (c : Resources base) :
    (inputArea c.cpu).base = c.cpu.regs.get .rdi ∧ (outputArea c.cpu).base = c.cpu.regs.get .rsi ∧
    (inputArea c.cpu).bytes = 96 ∧ (outputArea c.cpu).bytes = 96 ∧
    (outputArea c.cpu).Disjoint (inputArea c.cpu) ∧
    (frame c.cpu).base = c.cpu.regs.get .rsp - 1264#64 ∧ (frame c.cpu).bytes = 1264 ∧
    specification.stepBound c = 1550000 :=
  ⟨rfl, rfl, rfl, rfl, c.outputInput, rfl, rfl, rfl⟩

example {base : Val} (c : Resources base) (out : Cpu) (r : specification.result c out) :
    let a := readFp2 (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rdi)
    let b := readFp2 (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rsi)
    out.regs.get .rax = (if (expected a).isSome then 0#64 else 10#64) ∧
    (∀ z, expected a = some z → b.values = fromFp2 z ∧ b.canonical ∧ toFp2 b.values = z) ∧
    (expected a = none → ∀ p, (outputArea c.cpu).Contains p →
      out.mem.read p = c.cpu.mem.read p) ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧ out.ms = none := by
  intro a b
  have input : inputValue c.cpu = a.bytes := by
    unfold inputValue
    rw [BlsFp2Inverse.X86_64.limbs_view, BlsFp2Inverse.X86_64.limbs_view]
    rfl
  have ref := congrArg reference input |>.trans (direct a)
  have ok : accepted c.cpu = (expected a).isSome := by
    unfold accepted
    rw [ref, Option.isSome_map]
  refine ⟨r.status.trans (by rw [ok]), ?_, ?_, r.pc, r.stack, r.saved, r.platform, r.live⟩
  · intro z hz
    have result : b.values = fromFp2 z := r.value _ (by rw [ref, hz]; rfl)
    exact ⟨result, decoded_root b z result⟩
  · intro no
    exact r.failure (by rw [ok, no]; rfl)

example {base : Val} (c : Resources base) (env : c.Environment) (trace : List Event)
    (out : Cpu) (run : specification.scheduled c env trace out) :
    LinkedSchedule (family base) c.authority env 0 c.cpu trace out ∧
    ∃ serial, LinkedReplay (family base) c.authority c.cpu trace serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p :=
  run

end X86_64

end Crypto.BlsFp2Sqrt
