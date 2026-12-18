import Proofs.BlsG2MulEqual

set_option maxRecDepth 120000
set_option maxHeartbeats 8000000

open Crypto.Baseline

namespace Crypto.BlsG2Mul

open Crypto.BlsG2Double (pointRegion pointValue readPoint decode coordinates)

open EthLib.Cryptography.Bls (G1 G2)

example (k : Nat) (p : G2) :
    reference k p = G1.add (run k p 256 G1.zero) G1.zero := rfl

example (k : Nat) (p : G2) (h : k < 2^256) (curve : Crypto.BlsG2Double.onCurve p) :
    G1.projectiveEq (reference k p) (G1.mulNat p k) = true :=
  reference_projective_all k p h curve

example : Stateless.Equal ARM64.bls_g2_mul.requirements := ARM64.bls_g2_mul.equal
example : Stateless.Equal Standard.X86_64.bls_g2_mul.requirements := Standard.X86_64.bls_g2_mul.equal
example : Stateless.Equal Standard.X86_64.ADX.bls_g2_mul.requirements := Standard.X86_64.ADX.bls_g2_mul.equal
example : Stateless.Equal Standard.RISCV64.bls_g2_mul.requirements := Standard.RISCV64.bls_g2_mul.equal

namespace ARM64

open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

example {base} (c : Call base) :
    let s := c.invocation.cpu
    s.pc = base ∧ s.pc = (imageAt base .wrapper).base ∧
    pointRegion (point s) = ⟨s.readReg64 .x0, 288⟩ ∧ (s.readReg64 .x0).toNat % 8 = 0 ∧
    scalarRegion s = ⟨s.readReg64 .x1, 32⟩ ∧ (s.readReg64 .x1).toNat % 8 = 0 ∧
    pointRegion (output s) = ⟨s.readReg64 .x2, 288⟩ ∧ (s.readReg64 .x2).toNat % 8 = 0 ∧
    (pointRegion (output s)).Disjoint (pointRegion (point s)) ∧
    (pointRegion (output s)).Disjoint (scalarRegion s) ∧
    stackRegion s = ⟨s.sp - 2720#64, 2720⟩ ∧ specification.stepBound c = 10108866 :=
  ⟨c.invocation.pc, c.invocation.pc, rfl, c.invocation.alignedSource, rfl, c.invocation.alignedScalar, rfl, c.invocation.alignedOutput, c.invocation.disjoint, c.invocation.outScalar, rfl, rfl⟩

example {base} (c : Call base) (out : Arm64.State) (result : specification.result c out) :
    let s := c.invocation.cpu
    (Crypto.BlsG2Double.onCurve (decode (readPoint s.mem (s.readReg64 .x0))) →
      G1.projectiveEq (decode (readPoint out.mem (s.readReg64 .x2)))
        (G1.mulNat (decode (readPoint s.mem (s.readReg64 .x0))) (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (s.readReg64 .x1)).value) = true) ∧
    pointValue out.mem (s.readReg64 .x2) = coordinates (reference (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (s.readReg64 .x1)).value (decode (readPoint s.mem (s.readReg64 .x0)))) ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
    out.readReg64 .x18 = s.readReg64 .x18 ∧ out.vregs = s.vregs ∧
    ModeledCPUABI s out ∧ out.status = .Running ∧
    ∀ p, (scopeAt base s).protected p → ¬(scopeAt base s).exclusive p → out.mem.cells p = s.mem.cells p :=
  ⟨result.projective, result.value, result.status, result.caller.returns, result.caller.stack,
    result.abi.x18_to_x30 ⟨18, by decide⟩ (by decide), result.abi.vectors, result.abi, result.caller.live, result.frame⟩

example {base} (c : Call base) (env : c.Environment) (trace : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env trace out) :
    let s := c.invocation.cpu
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 s trace out ∧
    (∀ fpcr : BitVec 32, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨s, fpcr⟩ trace ⟨out, fpcr⟩) ∧
    ∃ serial, Crypto.ARM64.Linked.LinkedExecution (imageAt base) s trace serial ∧
      pointValue serial.mem (s.readReg64 .x2) = coordinates (reference (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (s.readReg64 .x1)).value (decode (readPoint s.mem (s.readReg64 .x0)))) ∧
      ∀ p, ¬(scopeAt base s).exclusive p → serial.mem.cells p = s.mem.cells p := run

end ARM64

namespace Standard.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree RAMWindow)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example {base} (c : Resources base) :
    c.cpu.pc = base ∧ (linkedAt c.cpu).address .main = base ∧
    pointRegion (point c.cpu) = ⟨c.cpu.reg 10#5, 288⟩ ∧ (c.cpu.reg 10#5).toNat % 8 = 0 ∧
    scalarRegion c.cpu = ⟨c.cpu.reg 11#5, 32⟩ ∧ (c.cpu.reg 11#5).toNat % 8 = 0 ∧
    pointRegion (output c.cpu) = ⟨c.cpu.reg 12#5, 288⟩ ∧ (c.cpu.reg 12#5).toNat % 8 = 0 ∧
    (pointRegion (output c.cpu)).Disjoint (pointRegion (point c.cpu)) ∧
    (pointRegion (output c.cpu)).Disjoint (scalarRegion c.cpu) ∧
    stackRegion c.cpu = ⟨c.cpu.reg 2#5 - 2752#64, 2752⟩ ∧ specification.stepBound c = 23270969 :=
  ⟨c.pc, c.pc, rfl, c.sourceAligned, rfl, c.scalarAligned, rfl, c.outputAligned, c.disjoint, c.outScalar, rfl, rfl⟩

example {base} (c : Resources base) (env : c.Environment) :
    c.cpu.mem.read8 (base + 290#64) = 0x01#8 ∧
    c.cpu.mem.read8 (base + 291#64) = 0x00#8 ∧
    (∀ r : FullImage, Crypto.RISCV64.SailPort.ChunkCodePlacement
      ((linkedAt c.cpu).bytes r) ((linkedAt c.cpu).address r) c.cpu.mem) ∧
    ∀ p, (scopeAt c.cpu).protected p → RAMWindow p 1 := by
  have a := c.padding.main 0 (by decide)
  have b := c.padding.main 1 (by decide)
  rw [c.pc] at a b
  exact ⟨a, b, env.placement, env.ram⟩

example {base} (c : Resources base) (out : CPU) (result : specification.result c out) :
    (Crypto.BlsG2Double.onCurve (decode (readPoint c.cpu.mem (c.cpu.reg 10#5))) →
      G1.projectiveEq (decode (readPoint out.mem (c.cpu.reg 12#5)))
        (G1.mulNat (decode (readPoint c.cpu.mem (c.cpu.reg 10#5))) (Crypto.P256.ModAdd.RISCV64.readLimbs c.cpu.mem (c.cpu.reg 11#5)).value) = true) ∧
    pointValue out.mem (c.cpu.reg 12#5) = coordinates (reference (Crypto.P256.ModAdd.RISCV64.readLimbs c.cpu.mem (c.cpu.reg 11#5)).value (decode (readPoint c.cpu.mem (c.cpu.reg 10#5)))) ∧
    out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    (out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5) ∧
    ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p :=
  ⟨result.projective, result.value, result.status, result.caller.pc, result.caller.sp, result.caller.saved, result.platform, result.frame⟩

example {base} (c : Resources base) (env : c.Environment) (trace : List (List Access)) (out : CPU)
    (run : specification.scheduled c env trace out) :
    (∃ final, SailRun env.schedule 0 env.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    ∃ serial, Crypto.RISCV64.Linked.Replay (linkedAt c.cpu) c.cpu trace serial ∧
      pointValue serial.mem (c.cpu.reg 12#5) = coordinates (reference (Crypto.P256.ModAdd.RISCV64.readLimbs c.cpu.mem (c.cpu.reg 11#5)).value (decode (readPoint c.cpu.mem (c.cpu.reg 10#5)))) ∧
      ReturnFacts c.cpu serial ∧ serial.reg 10#5 = 0#64 ∧ (serial.reg 3#5 = c.cpu.reg 3#5 ∧ serial.reg 4#5 = c.cpu.reg 4#5) ∧
      ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

end Standard.RISCV64

namespace Standard.X86_64

open X86
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.X86_64 (Event byteView savedReg platformState Environment)

example (c : @Call ⟨false⟩ base) : (@specification ⟨false⟩).stepBound c = 15326756 := by change @stepsBound ⟨false⟩ = _; decide +kernel
example (c : @Call ⟨true⟩ base) : (@specification ⟨true⟩).stepBound c = 11051258 := by change @stepsBound ⟨true⟩ = _; decide +kernel

variable [FeatureProfile]

example {base} (c : Call base) :
    c.cpu.rip = base ∧ FullImage.wrapper.addr c.cpu = base ∧
    pointRegion (point c.cpu) = ⟨c.cpu.regs.get .rdi, 288⟩ ∧ (c.cpu.regs.get .rdi).toNat % 8 = 0 ∧
    scalarRegion c.cpu = ⟨c.cpu.regs.get .rsi, 32⟩ ∧ (c.cpu.regs.get .rsi).toNat % 8 = 0 ∧
    pointRegion (output c.cpu) = ⟨c.cpu.regs.get .rdx, 288⟩ ∧ (c.cpu.regs.get .rdx).toNat % 8 = 0 ∧
    (pointRegion (output c.cpu)).Disjoint (pointRegion (point c.cpu)) ∧
    (pointRegion (output c.cpu)).Disjoint (scalarRegion c.cpu) ∧
    stackRegion c.cpu = ⟨c.cpu.regs.get .rsp - 2616#64, 2616⟩ ∧ linkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ :=
  ⟨c.pc, c.pc, rfl, c.alignedSource, rfl, c.alignedScalar, rfl, c.alignedOutput, c.disjoint, c.outScalar, rfl, rfl⟩

example {base} (c : Call base) (out : Cpu) (result : specification.result c out) :
    (Crypto.BlsG2Double.onCurve (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi))) →
      G1.projectiveEq (decode (readPoint (byteView out.mem) (c.cpu.regs.get .rdx)))
        (G1.mulNat (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi))) (Crypto.P256.ModMul.X86_64.readLimbs c.cpu.mem (c.cpu.regs.get .rsi)).value) = true) ∧
    pointValue (byteView out.mem) (c.cpu.regs.get .rdx) =
      coordinates (reference (Crypto.P256.ModMul.X86_64.readLimbs c.cpu.mem (c.cpu.regs.get .rsi)).value (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p :=
  ⟨result.projective, result.value, result.status, result.pc, result.stack, result.live, result.saved, result.platform, result.frame⟩

example {base} (c : Call base) (env : Environment (scopeAt base c.cpu)) (trace : List Event)
    (out : Cpu) (run : specification.scheduled c env trace out) :
    ScheduledPath c.cpu c.authority env 0 c.cpu trace out ∧
    ∃ serial, Path c.cpu c.authority c.cpu trace serial ∧
      pointValue (byteView serial.mem) (c.cpu.regs.get .rdx) =
        coordinates (reference (Crypto.P256.ModMul.X86_64.readLimbs c.cpu.mem (c.cpu.regs.get .rsi)).value (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))) ∧
      Returned c.cpu serial serial ∧ serial.regs.get .rax = 0#64 ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p →
        serial.mem.read p = c.cpu.mem.read p := by
  obtain ⟨scheduled, serial, run, result⟩ := run
  exact ⟨scheduled, serial, run, result.value, result.caller, result.caller.status, result.outside⟩

end Standard.X86_64
end Crypto.BlsG2Mul
