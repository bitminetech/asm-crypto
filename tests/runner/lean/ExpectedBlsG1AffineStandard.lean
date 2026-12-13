import Proofs.BlsG1AffineEqual

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

open Crypto.BlsG1Affine
open Crypto.BlsG1Neg (Point)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fp G1)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

private theorem bytes_of_value (w : Words) (n : Nat) (value : w.value = n) :
    w.bytes = toLE 48 n := by
  rw [← value, ← ofLE_words, EthLib.Base.ByteOrder.toLE_ofLE]

private theorem coordinate_bytes (x y : Words) (p : Point)
    (value : (x.value, y.value) = reference p) :
    (x.bytes, y.bytes) = (toLE 48 (reference p).1, toLE 48 (reference p).2) :=
  congrArg₂ Prod.mk (bytes_of_value _ _ (congrArg Prod.fst value))
    (bytes_of_value _ _ (congrArg Prod.snd value))

example (p : Point) :
    reference p =
      let q : G1 Fp := ⟨toFp (ofLE p.x), toFp (ofLE p.y), toFp (ofLE p.z)⟩
      (fromFp q.toAffine.1, fromFp q.toAffine.2) := rfl

example (p : Point) (infinity : ofLE p.z = 0) : reference p = (0, 0) := by
  unfold reference decode
  change (let (x, y) := (if (toFp (ofLE p.z)).isZero then (0, 0)
    else ((toFp (ofLE p.x)) * ((toFp (ofLE p.z)).inverse * (toFp (ofLE p.z)).inverse),
      (toFp (ofLE p.y)) * (((toFp (ofLE p.z)).inverse * (toFp (ofLE p.z)).inverse) *
        (toFp (ofLE p.z)).inverse))); (fromFp x, fromFp y)) = _
  have zero : (toFp 0).isZero = true := by decide +kernel
  rw [infinity, if_pos zero]
  rfl

example : Crypto.Baseline.Stateless.Equal ARM64.Ambient.bls_g1_affine.requirements :=
  ARM64.Ambient.bls_g1_affine.equal
example : Crypto.Baseline.Stateless.Equal RISCV64.Ambient.bls_g1_affine.requirements :=
  RISCV64.Ambient.bls_g1_affine.equal
example : Crypto.Baseline.Stateless.Equal X86_64.Baseline.bls_g1_affine.requirements :=
  X86_64.Baseline.bls_g1_affine.equal
example : Crypto.Baseline.Stateless.Equal X86_64.Accelerated.bls_g1_affine.requirements :=
  X86_64.Accelerated.bls_g1_affine.equal

namespace Crypto.BlsG1Affine.ARM64.Ambient

example {base} (c : Invocation base) : specification.stepBound c = 231882 := rfl

example {base} (c : Invocation base) :
    (inputArea c.cpu).bytes = 144 ∧ (outputArea c.cpu).bytes = 96 ∧ (frame c.cpu).bytes = 1280 :=
  ⟨rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : Environment c)
    (trace : List Crypto.ARM64.Imported.InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env trace out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu trace out ∧
    (∀ fpcr, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ trace ⟨out, fpcr⟩) ∧
    ∃ serial, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu trace serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

example {base} (c : Invocation base) (out : Arm64.State) (h : Result c out) :
    outputValue c.cpu out = reference (inputPoint c.cpu) ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    Crypto.ARM64.Imported.ModeledCPUABI c.cpu out ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.value, h.status, h.returns, h.live, h.abi,
    fun p held outside => h.frame p held (fun x => outside (.inr x)) (fun x => outside (.inl x))⟩

example {base} (c : Invocation base) (out : Arm64.State) (result : Result c out) :
    out.readReg64 .x18 = c.cpu.readReg64 .x18 :=
  result.abi.x18_to_x30 ⟨18, by decide⟩ (by decide)

example {base} (c : Invocation base) (out) (result : Result c out) :
    ((Crypto.BlsFpNeg.ARM64.readWords out.mem ((Operand.output 0).address (ARM64.layout c.cpu))).bytes,
      (Crypto.BlsFpNeg.ARM64.readWords out.mem ((Operand.output 1).address (ARM64.layout c.cpu))).bytes) =
      let affine := reference (inputPoint c.cpu)
      (toLE 48 affine.1, toLE 48 affine.2) :=
  coordinate_bytes _ _ _ result.value

end Crypto.BlsG1Affine.ARM64.Ambient

namespace Crypto.BlsG1Affine.RISCV64.Ambient

open Crypto.BlsG1Affine.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort

example {base} (c : Caller base) : specification.stepBound c = 503360 := rfl

example {base} (c : Caller base) :
    (inputArea c.cpu).bytes = 144 ∧ (outputArea c.cpu).bytes = 96 ∧ (frame c.cpu).bytes = 1376 :=
  ⟨rfl, rfl, rfl⟩

example {base} (c : Caller base) (env : Environment c)
    (trace : List (List Access)) (out : CPU) (run : specification.scheduled c env trace out) :
    (∃ final, SailPath env.schedule c.cpu.pc 0 env.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    (∃ serial, FullPath c.cpu c.cpu trace serial ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) := run

example {base} (c : Caller base) (out : CPU) (h : Result c out) :
    outputValue c.cpu out = reference (inputPoint c.cpu) ∧ out.reg 10#5 = 0#64 ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 1#5 = c.cpu.reg 1#5 ∧ Kept c.cpu out ∧
    (∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.value, h.status, h.returns, h.stack, h.link, h.regs, h.frame⟩

example {base} (c : Caller base) (out) (result : Result c out) :
    ((Crypto.BlsFpMul.RISCV64.readLimbs out.mem ((Operand.output 0).address (layout c.cpu))).bytes,
      (Crypto.BlsFpMul.RISCV64.readLimbs out.mem ((Operand.output 1).address (layout c.cpu))).bytes) =
      let affine := reference (inputPoint c.cpu)
      (toLE 48 affine.1, toLE 48 affine.2) :=
  coordinate_bytes _ _ _ result.value

end Crypto.BlsG1Affine.RISCV64.Ambient

namespace Crypto.BlsG1Affine.X86_64

example {base} (c : @Caller ⟨false⟩ base) : (@specification ⟨false⟩).stepBound c = 502506 := rfl
example {base} (c : @Caller ⟨true⟩ base) : (@specification ⟨true⟩).stepBound c = 501618 := rfl

variable [FeatureProfile]

example {base} (c : Caller base) (p : X86.Val) :
    ((callAuthority c).readable p ↔ c.authority.readable p ∧ (scope c.cpu).protected p) ∧
    ((callAuthority c).writable p ↔ c.authority.writable p ∧ (scope c.cpu).exclusive p) ∧
    ((callAuthority c).executable p ↔ c.authority.executable p ∧ ∃ i : Image, (i.region c.cpu).Contains p) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

example {base} (c : Caller base) :
    (inputArea c.cpu).bytes = 144 ∧ (outputArea c.cpu).bytes = 96 ∧
    (frame c.cpu).bytes + (incoming c.cpu).bytes = 1216 :=
  ⟨rfl, rfl, rfl⟩

example {base} (c : Caller base) (env : c.Environment)
    (trace : List Crypto.X86_64.Event) (out : X86.Cpu) (run : specification.scheduled c env trace out) :
    ScheduledPath c.cpu c.authority env 0 c.cpu trace out ∧
    (∃ serial, Path c.cpu c.authority c.cpu trace serial ∧
      ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
        serial.mem.read p = c.cpu.mem.read p) := run

example {base} (c : Caller base) (out : X86.Cpu) (h : Result c out) :
    outputValue c.cpu out = reference (inputPoint c.cpu) ∧ out.regs.get .rax = 0#64 ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.ms = none ∧ (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    (∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p) :=
  ⟨h.value, h.status, h.returns, h.stack, h.live, h.saved, h.platform,
    fun p held outside => h.frame p held (fun x => outside (.inr x)) (fun x => outside (.inl x))⟩

example {base} (c : Caller base) (out) (result : Result c out) :
    ((Crypto.BlsFpMul.X86_64.readLimbs out.mem ((Operand.output 0).address (layout c.cpu))).bytes,
      (Crypto.BlsFpMul.X86_64.readLimbs out.mem ((Operand.output 1).address (layout c.cpu))).bytes) =
      let affine := reference (inputPoint c.cpu)
      (toLE 48 affine.1, toLE 48 affine.2) :=
  coordinate_bytes _ _ _ result.value

end Crypto.BlsG1Affine.X86_64
