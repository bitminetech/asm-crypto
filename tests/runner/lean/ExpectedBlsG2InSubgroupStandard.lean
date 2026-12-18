import Proofs.BlsG2InSubgroupEqual

set_option maxRecDepth 120000
set_option maxHeartbeats 8000000

open Crypto.Baseline

namespace Crypto.BlsG2InSubgroup

open Crypto.BlsG2Double (pointRegion pointValue readPoint decode coordinates)

open EthLib.Cryptography.Bls (G1 G2)

example (p : G2) (h : Crypto.BlsG2Double.onCurve p) :
    test p = G2.inSubgroup p :=
  reference_agrees p h

example : Stateless.Equal ARM64.bls_g2_in_subgroup.requirements := ARM64.bls_g2_in_subgroup.equal
example : Stateless.Equal X86_64.bls_g2_in_subgroup.requirements := X86_64.bls_g2_in_subgroup.equal
example : Stateless.Equal X86_64.ADX.bls_g2_in_subgroup.requirements := X86_64.ADX.bls_g2_in_subgroup.equal
example : Stateless.Equal RISCV64.bls_g2_in_subgroup.requirements := RISCV64.bls_g2_in_subgroup.equal

namespace ARM64

open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

example {base} (c : Call base) :
    let s := c.invocation.cpu
    s.pc = base ∧
    pointRegion (loc s .input) = ⟨s.readReg64 .x0, 288⟩ ∧ (s.readReg64 .x0).toNat % 8 = 0 ∧
    flagRegion s = ⟨s.readReg64 .x1, 8⟩ ∧ (s.readReg64 .x1).toNat % 8 = 0 ∧
    (flagRegion s).Valid ∧ (stack s).Disjoint (flagRegion s) ∧
    (flagRegion s).Disjoint (pointRegion (s.readReg64 .x0)) ∧
    stack s = ⟨s.sp - 3488#64, 3488⟩ ∧ specification.stepBound c = 10379046 := by
  exact ⟨c.invocation.pc,rfl,c.invocation.layout.s,rfl,c.invocation.flagAligned,c.invocation.flagValid,c.invocation.flagApart,
    fun p h => c.invocation.separate p (.inr h.1) (.inr (.inr h.2)),rfl,rfl⟩

example {base} (c : Call base) (out : Arm64.State) (result : specification.result c out) :
    let s := c.invocation.cpu
    (Crypto.BlsG2Double.onCurve (decode (readPoint s.mem (s.readReg64 .x0))) →
      out.mem.read64 (s.readReg64 .x1) = bit (G2.inSubgroup (decode (readPoint s.mem (s.readReg64 .x0))))) ∧
    out.mem.read64 (s.readReg64 .x1) = bit (test (decode (readPoint s.mem (s.readReg64 .x0)))) ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
    out.readReg64 .x18 = s.readReg64 .x18 ∧ out.vregs = s.vregs ∧
    ModeledCPUABI s out ∧ out.status = .Running ∧
    ∀ p, (scopeAt base s).protected p → ¬(scopeAt base s).exclusive p → out.mem.cells p = s.mem.cells p :=
  ⟨result.ethlib, result.value, result.status, result.caller.returns, result.caller.stack,
    result.abi.x18_to_x30 ⟨18, by decide⟩ (by decide), result.abi.vectors, result.abi, result.caller.live, result.frame⟩

example {base} (c : Call base) (env : c.Environment) (trace : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env trace out) :
    let s := c.invocation.cpu
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 s trace out ∧
    (∀ fpcr : BitVec 32, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨s, fpcr⟩ trace ⟨out, fpcr⟩) ∧
    ∃ serial, Crypto.ARM64.Linked.LinkedExecution (imageAt base) s trace serial ∧
      serial.mem.read64 (s.readReg64 .x1) = bit (test (decode (readPoint s.mem (s.readReg64 .x0)))) ∧
      ∀ p, ¬(scopeAt base s).exclusive p → serial.mem.cells p = s.mem.cells p := run

end ARM64

namespace RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree RAMWindow)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example {base} (c : Resources base) :
    c.cpu.pc = base ∧
    pointRegion (loc c.cpu .input) = ⟨c.cpu.reg 10#5, 288⟩ ∧ (c.cpu.reg 10#5).toNat % 8 = 0 ∧
    flagRegion c.cpu = ⟨c.cpu.reg 11#5, 8⟩ ∧ (c.cpu.reg 11#5).toNat % 8 = 0 ∧
    (flagRegion c.cpu).Valid ∧ (stack c.cpu).Disjoint (flagRegion c.cpu) ∧
    (flagRegion c.cpu).Disjoint (pointRegion (c.cpu.reg 10#5)) ∧
    stack c.cpu = ⟨c.cpu.reg 2#5 - 3488#64, 3488⟩ ∧ specification.stepBound c = 23863002 := by
  exact ⟨c.pc,rfl,c.layout.s,rfl,c.flagAligned,c.flagValid,c.flagApart,
    fun p h => c.separate p (.inr h.1) (.inr (.inr h.2)),rfl,rfl⟩

example {base} (c : Resources base) (env : c.Environment) :
    c.cpu.mem.read8 (base + 204#64) = 0x13#8 ∧
    c.cpu.mem.read8 (base + 205#64) = 0x00#8 ∧
    (∀ r : FullImage, Crypto.RISCV64.SailPort.ChunkCodePlacement
      ((linkedAt c.cpu).bytes r) ((linkedAt c.cpu).address r) c.cpu.mem) ∧
    ∀ p, (scopeAt c.cpu).protected p → RAMWindow p 1 := by
  have a := c.padding 0 (by decide)
  have b := c.padding 1 (by decide)
  rw [c.pc] at a b
  exact ⟨a, b, c.program.place, env.ram⟩

example {base} (c : Resources base) (out : CPU) (result : specification.result c out) :
    (Crypto.BlsG2Double.onCurve (decode (readPoint c.cpu.mem (c.cpu.reg 10#5))) →
      out.mem.read64 (c.cpu.reg 11#5) = bit (G2.inSubgroup (decode (readPoint c.cpu.mem (c.cpu.reg 10#5))))) ∧
    out.mem.read64 (c.cpu.reg 11#5) = bit (test (decode (readPoint c.cpu.mem (c.cpu.reg 10#5)))) ∧
    out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    (out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5) ∧
    ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p :=
  ⟨result.ethlib, result.value, result.caller.status, result.caller.pc, result.caller.sp, result.caller.saved, result.platform, result.frame⟩

example {base} (c : Resources base) (env : c.Environment) (trace : List (List Access)) (out : CPU)
    (run : specification.scheduled c env trace out) :
    ∃ final serial, Physical c.cpu env.toAmbient 0 env.initial c.cpu c.cpu trace final serial out ∧
      Retirement env.schedule 0 env.initial c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.initial final ∧
      Crypto.RISCV64.BorrowAgreement (scopeAt c.cpu).protected serial out ∧
      serial.mem.read64 (c.cpu.reg 11#5) = bit (test (decode (readPoint c.cpu.mem (c.cpu.reg 10#5)))) ∧
      Returned c.cpu serial ∧ (serial.reg 3#5 = c.cpu.reg 3#5 ∧ serial.reg 4#5 = c.cpu.reg 4#5) ∧
      ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

end RISCV64

namespace X86_64

open X86
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.X86_64 (Event byteView savedReg platformState Environment)

example (c : @Resources ⟨false⟩ base) : (@specification ⟨false⟩).stepBound c = 15888935 := by change @stepsBound ⟨false⟩ = _; decide +kernel
example (c : @Resources ⟨true⟩ base) : (@specification ⟨true⟩).stepBound c = 11595677 := by change @stepsBound ⟨true⟩ = _; decide +kernel

variable [FeatureProfile]

example {base} (c : Resources base) :
    c.cpu.rip = base ∧
    pointRegion (loc c.cpu .input) = ⟨c.cpu.regs.get .rdi, 288⟩ ∧ (c.cpu.regs.get .rdi).toNat % 8 = 0 ∧
    flagRegion c.cpu = ⟨c.cpu.regs.get .rsi, 8⟩ ∧ (c.cpu.regs.get .rsi).toNat % 8 = 0 ∧
    (flagRegion c.cpu).Valid ∧ (stack c.cpu).Disjoint (flagRegion c.cpu) ∧
    (flagRegion c.cpu).Disjoint (pointRegion (c.cpu.regs.get .rdi)) ∧
    stack c.cpu = ⟨c.cpu.regs.get .rsp - 3608#64, 3608⟩ ∧ entryLink c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ := by
  exact ⟨c.pc,rfl,c.layout.s,rfl,c.flagAligned,c.flagValid,c.flagApart,
    fun p h => c.separate p (.inr h.1) (.inr (.inr (.inr h.2))),rfl,rfl⟩

example {base} (c : Resources base) (out : Cpu) (result : specification.result c out) :
    (Crypto.BlsG2Double.onCurve (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi))) →
      (byteView out.mem).read64 (c.cpu.regs.get .rsi) = bit (G2.inSubgroup (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi))))) ∧
    (byteView out.mem).read64 (c.cpu.regs.get .rsi) = bit (test (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p :=
  ⟨result.ethlib, result.value, result.status, result.pc, result.stack, result.live, result.saved, result.platform, result.frame⟩

example {base} (c : Resources base) (env : Environment (scopeAt base c.cpu)) (trace : List Event)
    (out : Cpu) (run : specification.scheduled c env trace out) :
    Scheduled base c.authority env 0 c.cpu trace out ∧
    ∃ serial, Serial base c.authority c.cpu trace serial ∧
      (byteView serial.mem).read64 (c.cpu.regs.get .rsi) = bit (test (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))) ∧
      serial.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ serial.regs.get .rax = 0#64 ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p →
        serial.mem.read p = c.cpu.mem.read p := by
  obtain ⟨scheduled, serial, result, _⟩ := run
  exact ⟨scheduled, serial, result.path.serial, result.value, result.pc, result.status, result.frame⟩

end X86_64
end Crypto.BlsG2InSubgroup
