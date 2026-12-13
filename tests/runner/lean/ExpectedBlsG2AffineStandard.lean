import Proofs.BlsG2AffineEqual

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

open Crypto.BlsG2Affine
open Crypto.BlsG2Neg (Point)
open Crypto.BlsFp6Mul (fromFp2 toFp2 reduced)
open EthLib.Cryptography.Bls (G1 G2)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

example (p : Point) :
    reference p =
      let q : G2 :=
        ⟨toFp2 (Crypto.BlsFp6MulV.representative p.x),
         toFp2 (Crypto.BlsFp6MulV.representative p.y),
         toFp2 (Crypto.BlsFp6MulV.representative p.z)⟩
      (fromFp2 (G1.toAffine q).1, fromFp2 (G1.toAffine q).2) := rfl

example (p : Point) (infinity : (decode p).z = 0) :
    reference p = ((0, 0), (0, 0)) :=
  reference_infinity p infinity

example : Crypto.Baseline.Stateless.Equal ARM64.Ambient.bls_g2_affine.requirements :=
  ARM64.Ambient.bls_g2_affine.equal
example : Crypto.Baseline.Stateless.Equal RISCV64.Ambient.bls_g2_affine.requirements :=
  RISCV64.Ambient.bls_g2_affine.equal
example : Crypto.Baseline.Stateless.Equal X86_64.Baseline.bls_g2_affine.requirements :=
  X86_64.Baseline.bls_g2_affine.equal
example : Crypto.Baseline.Stateless.Equal X86_64.Accelerated.bls_g2_affine.requirements :=
  X86_64.Accelerated.bls_g2_affine.equal

namespace Crypto.BlsG2Affine.ARM64.Ambient

example {base} (c : Invocation base) : specification.stepBound c = 237465 := rfl

example {base} (c : Invocation base) :
    (inputArea c.cpu).base = c.cpu.readReg64 .x0 ∧ (inputArea c.cpu).bytes = 288 ∧
    (outputArea c.cpu).base = c.cpu.readReg64 .x1 ∧ (outputArea c.cpu).bytes = 192 ∧
    (frame c.cpu).bytes = 1552 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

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
    reduced (outputValue c.cpu out).1 ∧ reduced (outputValue c.cpu out).2 ∧
    (toFp2 (outputValue c.cpu out).1, toFp2 (outputValue c.cpu out).2) =
      (decode (inputPoint c.cpu)).toAffine ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    Crypto.ARM64.Imported.ModeledCPUABI c.cpu out ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.value, h.canonical.1, h.canonical.2, h.decoded, h.status, h.returns, h.live, h.abi,
    fun p held outside => h.frame p held (fun x => outside (.inr x)) (fun x => outside (.inl x))⟩

example {base} (c : Invocation base) (out : Arm64.State) (result : Result c out) :
    out.readReg64 .x18 = c.cpu.readReg64 .x18 :=
  result.abi.x18_to_x30 ⟨18, by decide⟩ (by decide)

end Crypto.BlsG2Affine.ARM64.Ambient

namespace Crypto.BlsG2Affine.RISCV64.Ambient

open Crypto.BlsG2Affine.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort

example {base} (c : Caller base) : specification.stepBound c = 515099 := rfl

example {base} (c : Caller base) :
    (inputArea c.cpu).base = c.cpu.reg 10#5 ∧ (inputArea c.cpu).bytes = 288 ∧
    (outputArea c.cpu).base = c.cpu.reg 11#5 ∧ (outputArea c.cpu).bytes = 192 ∧
    (frame c.cpu).bytes = 1648 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Caller base) (i : Fin 2) :
    c.cpu.mem.read8 (c.cpu.pc + BitVec.ofNat 64
      (Crypto.Keccak256.byteLength riscvInstructions + i.val)) = 0#8 := by
  have fetch := c.fetchSuffix i.val i.isLt
  fin_cases i <;> exact fetch

example {base} (c : Caller base) (env : Environment c)
    (trace : List (List Access)) (out : CPU) (run : specification.scheduled c env trace out) :
    (∃ final, SailPath env.schedule (inverseBase c.cpu) 0 env.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    (∃ serial, FullPath c.cpu c.cpu trace serial ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) := run

example {base} (c : Caller base) (out : CPU) (h : Result c out) :
    outputValue c.cpu out = reference (inputPoint c.cpu) ∧
    reduced (outputValue c.cpu out).1 ∧ reduced (outputValue c.cpu out).2 ∧
    (toFp2 (outputValue c.cpu out).1, toFp2 (outputValue c.cpu out).2) =
      (decode (inputPoint c.cpu)).toAffine ∧ out.reg 10#5 = 0#64 ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 1#5 = c.cpu.reg 1#5 ∧ Kept c.cpu out ∧
    (∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.value, h.canonical.1, h.canonical.2, h.decoded, h.status, h.returns, h.stack, h.link, h.regs,
    fun p held outside => h.frame p held (fun x => outside (.inr x)) (fun x => outside (.inl x))⟩

end Crypto.BlsG2Affine.RISCV64.Ambient

namespace Crypto.BlsG2Affine.X86_64

example {base} (c : @Caller ⟨false⟩ base) : (@specification ⟨false⟩).stepBound c = 510650 := rfl
example {base} (c : @Caller ⟨true⟩ base) : (@specification ⟨true⟩).stepBound c = 507320 := rfl

variable [FeatureProfile]

example {base} (c : Caller base) (p : X86.Val) :
    ((callAuthority c).readable p ↔ c.authority.readable p ∧ (scope c.cpu).protected p) ∧
    ((callAuthority c).writable p ↔ c.authority.writable p ∧ (scope c.cpu).exclusive p) ∧
    ((callAuthority c).executable p ↔ c.authority.executable p ∧ ∃ i : Image, (i.region c.cpu).Contains p) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

example {base} (c : Caller base) :
    (inputArea c.cpu).base = c.cpu.regs.get .rdi ∧ (inputArea c.cpu).bytes = 288 ∧
    (outputArea c.cpu).base = c.cpu.regs.get .rsi ∧ (outputArea c.cpu).bytes = 192 ∧
    (frame c.cpu).bytes + (incoming c.cpu).bytes = 1520 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Caller base) (env : c.Environment)
    (trace : List Crypto.X86_64.Event) (out : X86.Cpu) (run : specification.scheduled c env trace out) :
    ScheduledPath c.cpu c.authority env 0 c.cpu trace out ∧
    (∃ serial, Path c.cpu c.authority c.cpu trace serial ∧
      ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
        serial.mem.read p = c.cpu.mem.read p) := run

example {base} (c : Caller base) (out : X86.Cpu) (h : Result c out) :
    outputValue c.cpu out = reference (inputPoint c.cpu) ∧
    reduced (outputValue c.cpu out).1 ∧ reduced (outputValue c.cpu out).2 ∧
    (toFp2 (outputValue c.cpu out).1, toFp2 (outputValue c.cpu out).2) =
      (decode (inputPoint c.cpu)).toAffine ∧ out.regs.get .rax = 0#64 ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.ms = none ∧ (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    (∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p) :=
  ⟨h.value, h.canonical.1, h.canonical.2, h.decoded, h.status, h.returns, h.stack, h.live, h.saved, h.platform,
    fun p held outside => h.frame p held (fun x => outside (.inr x)) (fun x => outside (.inl x))⟩

end Crypto.BlsG2Affine.X86_64
