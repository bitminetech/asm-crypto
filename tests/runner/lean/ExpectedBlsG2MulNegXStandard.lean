import Proofs.BlsG2MulNegXEqual

set_option maxRecDepth 120000
set_option maxHeartbeats 8000000

open Crypto.Baseline

namespace Crypto.BlsG2MulNegX

open Crypto.BlsG2Double (pointRegion pointValue readPoint decode coordinates)

open EthLib.Cryptography.Bls (G1 G2)

example (p : G2) (h : Crypto.BlsG2Double.onCurve p) :
    G1.projectiveEq (positive p) (G1.mulNat p EthLib.Cryptography.Bls.blsX) = true ∧
    G1.projectiveEq (negative p) (EthLib.Cryptography.Bls.HashToCurve.mulNegX p) = true :=
  reference_agrees p h

example : Stateless.Equal ARM64.bls_g2_mul_neg_x.requirements := ARM64.bls_g2_mul_neg_x.equal
example : Stateless.Equal X86_64.bls_g2_mul_neg_x.requirements := X86_64.bls_g2_mul_neg_x.equal
example : Stateless.Equal X86_64.ADX.bls_g2_mul_neg_x.requirements := X86_64.ADX.bls_g2_mul_neg_x.equal
example : Stateless.Equal RISCV64.bls_g2_mul_neg_x.requirements := RISCV64.bls_g2_mul_neg_x.equal

namespace ARM64

open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

example {base} (c : Call base) :
    let s := c.invocation.cpu
    s.pc = base ∧ s.pc = (imageAt base .wrapper).base ∧
    pointRegion (point s) = ⟨s.readReg64 .x0, 288⟩ ∧ (s.readReg64 .x0).toNat % 8 = 0 ∧
    pointRegion (pos s) = ⟨s.readReg64 .x1, 288⟩ ∧ (s.readReg64 .x1).toNat % 8 = 0 ∧
    pointRegion (neg s) = ⟨s.readReg64 .x2, 288⟩ ∧ (s.readReg64 .x2).toNat % 8 = 0 ∧
    (pointRegion (pos s)).Disjoint (pointRegion (point s)) ∧
    (pointRegion (neg s)).Disjoint (pointRegion (point s)) ∧
    (pointRegion (pos s)).Disjoint (pointRegion (neg s)) ∧
    (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (parameter base)).value = EthLib.Cryptography.Bls.blsX ∧
    stackRegion s = ⟨s.sp - 2816#64, 2816⟩ ∧ specification.stepBound c = 10108995 :=
  ⟨c.invocation.pc, c.invocation.pc, rfl, c.invocation.alignedSource, rfl, c.invocation.alignedPos, rfl, c.invocation.alignedNeg,
    c.invocation.immutable .pos .point, c.invocation.immutable .neg .point,
    c.invocation.disjoint .pos .neg (by decide), c.invocation.parameterMatches, rfl, rfl⟩

example {base} (c : Call base) (out : Arm64.State) (result : specification.result c out) :
    let s := c.invocation.cpu
    (Crypto.BlsG2Double.onCurve (decode (readPoint s.mem (s.readReg64 .x0))) →
      G1.projectiveEq (decode (readPoint out.mem (s.readReg64 .x1))) (G1.mulNat (decode (readPoint s.mem (s.readReg64 .x0))) EthLib.Cryptography.Bls.blsX) = true ∧
      G1.projectiveEq (decode (readPoint out.mem (s.readReg64 .x2))) (EthLib.Cryptography.Bls.HashToCurve.mulNegX (decode (readPoint s.mem (s.readReg64 .x0)))) = true) ∧
    pointValue out.mem (s.readReg64 .x1) = coordinates (positive (decode (readPoint s.mem (s.readReg64 .x0)))) ∧
      pointValue out.mem (s.readReg64 .x2) = coordinates (negative (decode (readPoint s.mem (s.readReg64 .x0)))) ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
    out.readReg64 .x18 = s.readReg64 .x18 ∧ out.vregs = s.vregs ∧
    ModeledCPUABI s out ∧ out.status = .Running ∧
    ∀ p, (scopeAt base s).protected p → ¬(scopeAt base s).exclusive p → out.mem.cells p = s.mem.cells p :=
  ⟨result.projective, result.plus, result.minus, result.status, result.caller.returns, result.caller.stack,
    result.abi.x18_to_x30 ⟨18, by decide⟩ (by decide), result.abi.vectors, result.abi, result.caller.live, result.frame⟩

example {base} (c : Call base) (env : c.Environment) (trace : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env trace out) :
    let s := c.invocation.cpu
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 s trace out ∧
    (∀ fpcr : BitVec 32, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨s, fpcr⟩ trace ⟨out, fpcr⟩) ∧
    ∃ serial, Crypto.ARM64.Linked.LinkedExecution (imageAt base) s trace serial ∧
      pointValue serial.mem (s.readReg64 .x1) = coordinates (positive (decode (readPoint s.mem (s.readReg64 .x0)))) ∧
      pointValue serial.mem (s.readReg64 .x2) = coordinates (negative (decode (readPoint s.mem (s.readReg64 .x0)))) ∧
      ∀ p, ¬(scopeAt base s).exclusive p → serial.mem.cells p = s.mem.cells p := run

end ARM64

namespace RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree RAMWindow)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example {base} (c : Resources base) :
    c.cpu.pc = base ∧ (linkedAt c.cpu).address .main = base ∧
    pointRegion (point c.cpu) = ⟨c.cpu.reg 10#5, 288⟩ ∧ (c.cpu.reg 10#5).toNat % 8 = 0 ∧
    pointRegion (pos c.cpu) = ⟨c.cpu.reg 11#5, 288⟩ ∧ (c.cpu.reg 11#5).toNat % 8 = 0 ∧
    pointRegion (neg c.cpu) = ⟨c.cpu.reg 12#5, 288⟩ ∧ (c.cpu.reg 12#5).toNat % 8 = 0 ∧
    (pointRegion (pos c.cpu)).Disjoint (pointRegion (point c.cpu)) ∧
    (pointRegion (neg c.cpu)).Disjoint (pointRegion (point c.cpu)) ∧
    (pointRegion (pos c.cpu)).Disjoint (pointRegion (neg c.cpu)) ∧
    (Crypto.P256.ModAdd.RISCV64.readLimbs c.cpu.mem (parameter c.cpu)).value = EthLib.Cryptography.Bls.blsX ∧
    stackRegion c.cpu = ⟨c.cpu.reg 2#5 - 2864#64, 2864⟩ ∧ specification.stepBound c = 23271364 :=
  ⟨c.pc, c.pc, rfl, c.sourceAligned, rfl, c.posAligned, rfl, c.negAligned,
    c.immutable .pos .point, c.immutable .neg .point,
    c.disjoint .pos .neg (by decide), c.parameterMatches, rfl, rfl⟩

example {base} (c : Resources base) (env : c.Environment) :
    c.cpu.mem.read8 (base + 80#64) = 0x59#8 ∧
    c.cpu.mem.read8 (base + 81#64) = 0x71#8 ∧
    (∀ r : FullImage, Crypto.RISCV64.SailPort.ChunkCodePlacement
      ((linkedAt c.cpu).bytes r) ((linkedAt c.cpu).address r) c.cpu.mem) ∧
    ∀ p, (scopeAt c.cpu).protected p → RAMWindow p 1 := by
  have a := c.padding.main 0 (by decide)
  have b := c.padding.main 1 (by decide)
  rw [c.pc] at a b
  exact ⟨a, b, env.placement, env.ram⟩

example {base} (c : Resources base) (out : CPU) (result : specification.result c out) :
    (Crypto.BlsG2Double.onCurve (decode (readPoint c.cpu.mem (c.cpu.reg 10#5))) →
      G1.projectiveEq (decode (readPoint out.mem (c.cpu.reg 11#5))) (G1.mulNat (decode (readPoint c.cpu.mem (c.cpu.reg 10#5))) EthLib.Cryptography.Bls.blsX) = true ∧
      G1.projectiveEq (decode (readPoint out.mem (c.cpu.reg 12#5))) (EthLib.Cryptography.Bls.HashToCurve.mulNegX (decode (readPoint c.cpu.mem (c.cpu.reg 10#5)))) = true) ∧
    pointValue out.mem (c.cpu.reg 11#5) = coordinates (positive (decode (readPoint c.cpu.mem (c.cpu.reg 10#5)))) ∧
      pointValue out.mem (c.cpu.reg 12#5) = coordinates (negative (decode (readPoint c.cpu.mem (c.cpu.reg 10#5)))) ∧
    out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    (out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5) ∧
    ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p :=
  ⟨result.projective, result.plus, result.minus, result.status, result.caller.pc, result.caller.sp, result.caller.saved, result.platform, result.frame⟩

example {base} (c : Resources base) (env : c.Environment) (trace : List (List Access)) (out : CPU)
    (run : specification.scheduled c env trace out) :
    (∃ final, SailRun env.schedule 0 env.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    ∃ serial, Crypto.RISCV64.Linked.Replay (linkedAt c.cpu) c.cpu trace serial ∧
      pointValue serial.mem (c.cpu.reg 11#5) = coordinates (positive (decode (readPoint c.cpu.mem (c.cpu.reg 10#5)))) ∧
      pointValue serial.mem (c.cpu.reg 12#5) = coordinates (negative (decode (readPoint c.cpu.mem (c.cpu.reg 10#5)))) ∧
      ReturnFacts c.cpu serial ∧ serial.reg 10#5 = 0#64 ∧ (serial.reg 3#5 = c.cpu.reg 3#5 ∧ serial.reg 4#5 = c.cpu.reg 4#5) ∧
      ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

end RISCV64

namespace X86_64

open X86
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.X86_64 (Event byteView savedReg platformState Environment)

example (c : @Call ⟨false⟩ base) : (@specification ⟨false⟩).stepBound c = 15326996 := by change @stepsBound ⟨false⟩ = _; decide +kernel
example (c : @Call ⟨true⟩ base) : (@specification ⟨true⟩).stepBound c = 11051498 := by change @stepsBound ⟨true⟩ = _; decide +kernel

variable [FeatureProfile]

example {base} (c : Call base) :
    c.cpu.rip = base ∧ FullImage.wrapper.addr c.cpu = base ∧
    pointRegion (point c.cpu) = ⟨c.cpu.regs.get .rdi, 288⟩ ∧ (c.cpu.regs.get .rdi).toNat % 8 = 0 ∧
    pointRegion (pos c.cpu) = ⟨c.cpu.regs.get .rsi, 288⟩ ∧ (c.cpu.regs.get .rsi).toNat % 8 = 0 ∧
    pointRegion (neg c.cpu) = ⟨c.cpu.regs.get .rdx, 288⟩ ∧ (c.cpu.regs.get .rdx).toNat % 8 = 0 ∧
    (pointRegion (pos c.cpu)).Disjoint (pointRegion (point c.cpu)) ∧
    (pointRegion (neg c.cpu)).Disjoint (pointRegion (point c.cpu)) ∧
    (pointRegion (pos c.cpu)).Disjoint (pointRegion (neg c.cpu)) ∧
    (Crypto.P256.ModAdd.ARM64.readLimbs (byteView c.cpu.mem) (parameter base)).value = EthLib.Cryptography.Bls.blsX ∧
    stackRegion c.cpu = ⟨c.cpu.regs.get .rsp - 2680#64, 2680⟩ ∧ entryLink c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ :=
  ⟨c.pc, c.pc, rfl, c.alignedSource, rfl, c.alignedPos, rfl, c.alignedNeg,
    c.immutable .pos .point, c.immutable .neg .point,
    c.disjoint .pos .neg (by decide), c.parameterMatches, rfl, rfl⟩

example {base} (c : Call base) (out : Cpu) (result : specification.result c out) :
    (Crypto.BlsG2Double.onCurve (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi))) →
      G1.projectiveEq (decode (readPoint (byteView out.mem) (c.cpu.regs.get .rsi))) (G1.mulNat (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi))) EthLib.Cryptography.Bls.blsX) = true ∧
      G1.projectiveEq (decode (readPoint (byteView out.mem) (c.cpu.regs.get .rdx))) (EthLib.Cryptography.Bls.HashToCurve.mulNegX (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))) = true) ∧
    pointValue (byteView out.mem) (c.cpu.regs.get .rsi) = coordinates (positive (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))) ∧
      pointValue (byteView out.mem) (c.cpu.regs.get .rdx) = coordinates (negative (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p :=
  ⟨result.projective, result.plus, result.minus, result.status, result.pc, result.stack, result.live, result.saved, result.platform, result.frame⟩

example {base} (c : Call base) (env : Environment (scopeAt base c.cpu)) (trace : List Event)
    (out : Cpu) (run : specification.scheduled c env trace out) :
    ScheduledPath c.cpu c.authority env 0 c.cpu trace out ∧
    ∃ serial, Path c.cpu c.authority c.cpu trace serial ∧
      pointValue (byteView serial.mem) (c.cpu.regs.get .rsi) = coordinates (positive (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))) ∧
      pointValue (byteView serial.mem) (c.cpu.regs.get .rdx) = coordinates (negative (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))) ∧
      serial.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ serial.regs.get .rax = 0#64 ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p →
        serial.mem.read p = c.cpu.mem.read p := by
  obtain ⟨scheduled, serial, run, result⟩ := run
  exact ⟨scheduled, serial, run, result.plus, result.minus, result.pc, result.status, result.outside⟩

end X86_64
end Crypto.BlsG2MulNegX
