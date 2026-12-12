import Proofs.BlsKeyValidateEqual

set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

namespace Crypto.BlsKeyValidate

open Crypto.Baseline
open EthLib.Cryptography.Bls (G1)
open Crypto.BlsFpNeg (FieldElement)

private theorem upstream (input : FieldElement) :
    reference input = if (G1.keyValidate input).toOption.isSome then 1#64 else 0#64 := rfl

namespace ARM64

open Arm64
open BlsG1Uncompress.ARM64 (inputBytes)
open BlsKeyValidatePoint.ARM64 (SamePublic)

example : Stateless.Equal specification.requirements := bls_key_validate.equal

example {base : Address} (c : Call base) (out : State) (h : specification.result c out) :
    out.readReg64 .x0 = 0#64 ∧
    out.mem.read64 (c.cpu.readReg64 .x1) = (if (G1.keyValidate (inputBytes c.cpu)).toOption.isSome then 1#64 else 0#64) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status, h.value.trans (upstream _), h.pc, h.stackRestored⟩

example {base : Address} (c : Call base) (out : State) (h : specification.result c out) :
    out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
      out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0 := h.platform

example {base : Address} (c : Call base) (env : c.Environment) (initialFPCR : BitVec 32) :
    ∃ out events, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, initialFPCR⟩ events ⟨out, initialFPCR⟩ ∧
      events.length ≤ instructionBound ∧ ScheduledResult c out :=
  referenceWithFPCR c env initialFPCR

example {base : Address} {a b : Call base} (left : a.Environment) (right : b.Environment)
    (same : SamePublic a.cpu b.cpu) (leftFPCR rightFPCR : BitVec 32) :
    ∃ u v events, FramedSchedule (imageAt base) left modelStep (modelEnvironment left) 0
        ⟨a.cpu, leftFPCR⟩ events ⟨u, leftFPCR⟩ ∧
      FramedSchedule (imageAt base) right modelStep (modelEnvironment right) 0
        ⟨b.cpu, rightFPCR⟩ events ⟨v, rightFPCR⟩ ∧
      events.length ≤ instructionBound ∧ ScheduledResult a u ∧ ScheduledResult b v :=
  pairedWithFPCR left right same leftFPCR rightFPCR

end ARM64

namespace RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree readGpr)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

example : Stateless.Equal specification.requirements := bls_key_validate.equal

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 = 0#64 ∧
    out.mem.read64 (c.cpu.reg 11#5) = (if (G1.keyValidate (callerBytes c.cpu)).toOption.isSome then 1#64 else 0#64) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
      out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.status, h.flag.trans (upstream _), h.pc, h.stack, h.gp, h.tp⟩

example {base : Addr} {c : Call base} (env : c.Environment) (events : List (List Access))
    (out : CPU) (h : SailExecution env events out) (result : specification.result c out) :
    ∃ final, NativeRun env.schedule 0 c.machine c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree c.machine final ∧
      readGpr final 3#5 = readGpr c.machine 3#5 ∧ readGpr final 4#5 = readGpr c.machine 4#5 := by
  obtain ⟨final, run, state, system⟩ := h
  refine ⟨final, run, state, system, ?_, ?_⟩
  · rw [state.regs.gprs, c.state.regs.gprs, result.gp]
  · rw [state.regs.gprs, c.state.regs.gprs, result.tp]

example {base : Addr} (c : Call base) :
    ∃ events final out, NativeRun (stationary fun _ => True) 0 c.machine c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree c.machine final ∧ events.length ≤ instructionBound ∧
      Result base c.cpu out ∧ ∀ p, ¬(scopeAt base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p :=
  serial c.entry c.resources c.board c.state

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out) (j : Nat)
    (within : j < Image.riscvFetchSuffix.size) :
    UInt8.ofBitVec (out.mem.read8 (base + BitVec.ofNat 64
      (Keccak256.byteLength Image.riscvInstructions + j))) = Image.riscvFetchSuffix[j] := by
  let address := base + BitVec.ofNat 64 (Keccak256.byteLength Image.riscvInstructions + j)
  have inside : (wrapperArea base).Contains address :=
    Crypto.ARM64.Imported.caller_region_contains_offset (wrapperArea base) c.resources.placement.window.noWrap _ (by
      change j < 2 at within
      change _ + j < _ + 2
      omega)
  have shared : (scopeAt base c.cpu).shared address := .inl inside
  have cells := h.frame address (.inl shared) (fun hit => c.resources.separated address hit shared)
  change UInt8.ofBitVec (out.mem.read8 address) = _
  rw [Arm64.Memory.read8, cells]
  exact c.resources.wrapperSuffix j within

end RISCV64

namespace X86_64

open X86
open BlsG1Uncompress.X86_64 (callerEncoded callerInput callerLink)

example {adx : Bool} {base : Val} {s : Cpu} {actual : Authority}
    (h : Resources adx base s actual) (p : Val)
    (owned : (workStack s).Contains p ∨ (callerLink s).Contains p ∨ (callerInput s).Contains p ∨
      BlsKeyValidatePoint.X86_64.literalAt adx (pointBase base) p) : actual.readable p :=
  h.read p owned

example : Stateless.Equal specification.requirements := bls_key_validate.equal

example {base : Val} (c : Caller base) (env : c.Environment)
    (events : List Crypto.X86_64.Event) (out : Cpu) (h : Scheduled c env events out) :
    Crypto.X86_64.Linked.LinkedSchedule (family c.adx base) c.outer env 0 c.cpu events out ∧
      ∃ serial, Crypto.X86_64.Linked.LinkedReplay (family c.adx base) (authority c.adx base c.cpu c.outer) c.cpu events serial ∧
        ∀ p, ¬(scopeAt c.adx base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p :=
  h

example {base : Val} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0#64 ∧
      out.mem.readSize .q (c.cpu.regs.get .rsi) =
        (if (G1.keyValidate (callerEncoded c.cpu)).toOption.isSome then 1#64 else 0#64) ∧
      out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
      Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu :=
  ⟨h.functional.status, h.functional.flag.trans (upstream _), h.functional.abi.stack,
    h.functional.abi.returnPC, h.functional.platform⟩

end X86_64

end Crypto.BlsKeyValidate
