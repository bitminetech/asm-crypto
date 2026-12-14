import Proofs.BlsG2DoubleEqual

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

open Crypto.Baseline

namespace Crypto.BlsG2Double

example (point : Crypto.BlsG2Neg.Point) :
    reference point = coordinates (EthLib.Cryptography.Bls.G1.double (decode point)) := rfl

example : Stateless.Equal ARM64.bls_g2_double.requirements := ARM64.bls_g2_double.equal
example : Stateless.Equal X86_64.bls_g2_double.requirements := X86_64.bls_g2_double.equal
example : Stateless.Equal X86_64.ADX.bls_g2_double.requirements := X86_64.ADX.bls_g2_double.equal
example : Stateless.Equal RISCV64.bls_g2_double.requirements := RISCV64.bls_g2_double.equal

namespace ARM64

open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

example {base} (c : Call base) :
    let s := c.invocation.cpu
    s.pc = base ∧ s.pc = (imageAt base .wrapper).base ∧
    pointRegion (layout s).source = ⟨s.readReg64 .x0, 288⟩ ∧ (s.readReg64 .x0).toNat % 8 = 0 ∧
    pointRegion (layout s).destination = ⟨s.readReg64 .x1, 288⟩ ∧ (s.readReg64 .x1).toNat % 8 = 0 ∧
    (pointRegion (layout s).destination).Disjoint (pointRegion (layout s).source) ∧
    stackRegion s = ⟨s.sp - 896#64, 896⟩ ∧ specification.stepBound c = 9235 :=
  ⟨c.invocation.pc, c.invocation.pc, rfl, c.invocation.alignedSource, rfl, c.invocation.alignedOutput, c.invocation.aliases, rfl, rfl⟩

example {base} (c : Call base) (out : Arm64.State) (result : specification.result c out) :
    let s := c.invocation.cpu
    pointValue out.mem (s.readReg64 .x1) = reference (readPoint s.mem (s.readReg64 .x0)) ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
    out.readReg64 .x18 = s.readReg64 .x18 ∧ out.vregs = s.vregs ∧
    ModeledCPUABI s out ∧ out.status = .Running ∧
    ∀ p, (scopeAt base s).protected p → ¬(scopeAt base s).exclusive p → out.mem.cells p = s.mem.cells p :=
  ⟨result.value, result.caller.status, result.caller.returns, result.caller.stack,
    result.abi.x18_to_x30 ⟨18, by decide⟩ (by decide), result.abi.vectors, result.abi, result.caller.live, result.frame⟩

example {base} (c : Call base) (env : c.Environment) (trace : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env trace out) :
    let s := c.invocation.cpu
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 s trace out ∧
    (∀ fpcr : BitVec 32, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨s, fpcr⟩ trace ⟨out, fpcr⟩) ∧
    ∃ serial, Crypto.ARM64.Linked.LinkedExecution (imageAt base) s trace serial ∧
      pointValue serial.mem (s.readReg64 .x1) = reference (readPoint s.mem (s.readReg64 .x0)) ∧
      ∀ p, ¬(scopeAt base s).exclusive p → serial.mem.cells p = s.mem.cells p := run

end ARM64

namespace RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree RAMWindow)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example {base} (c : Caller base) :
    c.cpu.pc = base ∧ Image.wrapper.addr c.cpu = base ∧
    pointRegion (layout c.cpu).source = ⟨c.cpu.reg 10#5, 288⟩ ∧ (c.cpu.reg 10#5).toNat % 8 = 0 ∧
    pointRegion (layout c.cpu).destination = ⟨c.cpu.reg 11#5, 288⟩ ∧ (c.cpu.reg 11#5).toNat % 8 = 0 ∧
    (pointRegion (layout c.cpu).destination).Disjoint (pointRegion (layout c.cpu).source) ∧
    stackRegion c.cpu = ⟨c.cpu.reg 2#5 - 896#64, 896⟩ ∧ specification.stepBound c = 20602 :=
  ⟨c.pc, c.pc, rfl, c.sourceAligned, rfl, c.outputAligned, c.aliases, rfl, rfl⟩

example {base} (c : Caller base) :
    -- The compressed return and its two fetch lookahead bytes precede the alignment padding.
    UInt8.ofBitVec (c.cpu.mem.read8 (base + 312#64)) = 0x82 ∧
    UInt8.ofBitVec (c.cpu.mem.read8 (base + 313#64)) = 0x80 ∧
    UInt8.ofBitVec (c.cpu.mem.read8 (base + 314#64)) = 0x01 ∧
    UInt8.ofBitVec (c.cpu.mem.read8 (base + 315#64)) = 0x00 := by
  have h := c.placed.image Image.wrapper
  have entry : Image.wrapper.addr c.cpu = base := c.pc
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [entry] using h 312 (by decide)
  · simpa only [entry] using h 313 (by decide)
  · simpa only [entry] using h 314 (by decide)
  · simpa only [entry] using h 315 (by decide)

example {base} (c : Caller base) (env : c.Environment) :
    c.cpu.mem.read8 (base + BitVec.ofNat 64 466) = 0x01#8 ∧
    c.cpu.mem.read8 (base + BitVec.ofNat 64 467) = 0x00#8 ∧
    (∀ i : Image, RAMWindow (i.addr c.cpu) (byteLength i.bytes + 2)) ∧
    ∀ p, (scopeAt c.cpu).protected p → RAMWindow p 1 :=
  ⟨c.fetchSuffix 0 (by decide), c.fetchSuffix 1 (by decide), env.placement.code, env.placement.data⟩

example {base} (c : Caller base) (out : CPU) (result : specification.result c out) :
    pointValue out.mem (c.cpu.reg 11#5) = reference (readPoint c.cpu.mem (c.cpu.reg 10#5)) ∧
    out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    (out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5) ∧
    ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p :=
  ⟨result.value, result.caller.status, result.caller.pc, result.caller.sp, result.caller.saved, result.platform, result.frame⟩

example {base} (c : Caller base) (env : c.Environment) (trace : List (List Access)) (out : CPU)
    (run : specification.scheduled c env trace out) :
    (∃ final, SailRun env.schedule 0 env.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    ∃ serial, Path c.cpu c.cpu trace serial ∧
      pointValue serial.mem (c.cpu.reg 11#5) = reference (readPoint c.cpu.mem (c.cpu.reg 10#5)) ∧
      ReturnFacts c.cpu serial ∧ (serial.reg 3#5 = c.cpu.reg 3#5 ∧ serial.reg 4#5 = c.cpu.reg 4#5) ∧
      ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

end RISCV64

namespace X86_64

open X86
open Crypto.X86_64 (Event byteView savedReg platformState Environment)

example (c : @Call ⟨false⟩ base) : (@specification ⟨false⟩).stepBound c = 13080 := rfl
example (c : @Call ⟨true⟩ base) : (@specification ⟨true⟩).stepBound c = 9528 := rfl

variable [FeatureProfile]

example {base} (c : Call base) :
    c.cpu.rip = base ∧ Image.wrapper.addr c.cpu = base ∧
    pointRegion (layout c.cpu).source = ⟨c.cpu.regs.get .rdi, 288⟩ ∧ (c.cpu.regs.get .rdi).toNat % 8 = 0 ∧
    pointRegion (layout c.cpu).destination = ⟨c.cpu.regs.get .rsi, 288⟩ ∧ (c.cpu.regs.get .rsi).toNat % 8 = 0 ∧
    (pointRegion (layout c.cpu).destination).Disjoint (pointRegion (layout c.cpu).source) ∧
    stackRegion c.cpu = ⟨c.cpu.regs.get .rsp - 856#64, 856⟩ ∧ linkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ :=
  ⟨c.pc, c.pc, rfl, c.alignedSource, rfl, c.alignedOutput, c.aliases, rfl, rfl⟩

example {base} (c : Call base) (out : Cpu) (result : specification.result c out) :
    pointValue (byteView out.mem) (c.cpu.regs.get .rsi) =
      reference (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p :=
  ⟨result.value, result.status, result.pc, result.stack, result.live, result.saved, result.platform, result.frame⟩

example {base} (c : Call base) (env : Environment (scopeAt base c.cpu)) (trace : List Event)
    (out : Cpu) (run : specification.scheduled c env trace out) :
    ScheduledPath c.cpu c.authority env 0 c.cpu trace out ∧
    ∃ serial, Path c.cpu c.authority c.cpu trace serial ∧
      pointValue (byteView serial.mem) (c.cpu.regs.get .rsi) =
        reference (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) ∧
      Returned c.cpu serial serial ∧
      ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (c.cpu.regs.get .rsi)).Contains p →
        serial.mem.read p = c.cpu.mem.read p := by
  obtain ⟨scheduled, serial, run, result⟩ := run
  exact ⟨scheduled, serial, run, result.value, result.caller, result.outside⟩

end X86_64
end Crypto.BlsG2Double
