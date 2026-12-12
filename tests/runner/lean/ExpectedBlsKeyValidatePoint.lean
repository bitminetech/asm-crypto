import Proofs.BlsKeyValidatePointEqual

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

namespace Crypto.BlsKeyValidatePoint

open Crypto.Baseline
open BlsFpNeg (FieldElement)
open EthLib.Cryptography.Bls (G1)
open BlsG1Uncompress (encodePoint)

private theorem upstreamStatus (bytes : FieldElement) :
    status bytes = if (G1.keyValidatePoint bytes).toOption.isSome then 0 else 5 := by
  unfold status reference
  cases G1.keyValidatePoint bytes <;> rfl

private theorem upstreamSuccess {bytes : FieldElement} {p : G1}
    (ok : G1.keyValidatePoint bytes = .ok p) :
    reference bytes = some (encodePoint p) := by
  simp [reference, ok, Except.toOption]

private theorem upstreamRejection {bytes : FieldElement}
    (bad : (G1.keyValidatePoint bytes).toOption = none) :
    reference bytes = none := by
  simp [reference, bad]

namespace ARM64

example : instructionBound = 8559317 := by decide
open BlsG1Uncompress.ARM64 (inputBytes)

example : Stateless.Equal specification.requirements := bls_key_validate_point.equal

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out) :
    out.readReg64 .x0 =
      (if (G1.keyValidatePoint (inputBytes c.cpu)).toOption.isSome then 0 else 5) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status.trans (upstreamStatus _), h.pc, h.stack⟩

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out)
    (reject : (G1.keyValidatePoint (inputBytes c.cpu)).toOption = none) (p : Address)
    (owned : (outputPoint c.cpu).Contains p) : out.mem.cells p = c.cpu.mem.cells p :=
  h.frame p (.inr (.inr owned)) (fun hit => c.invocation.outputApart p ⟨owned, hit⟩)
    (.inl (upstreamRejection reject))

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out)
    (p : G1) (ok : G1.keyValidatePoint (inputBytes c.cpu) = .ok p) :
    BlsG1Double.readPoint out.mem (outputPoint c.cpu).base = encodePoint p :=
  h.output _ (upstreamSuccess ok)

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out) :
    out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
      out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0 := h.platform

example {base : Address} (c : Call base) (env : c.Environment) (initialFPCR : BitVec 32) :
    ∃ out events, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, initialFPCR⟩ events ⟨out, initialFPCR⟩ ∧
      events.length ≤ instructionBound ∧ Result c out :=
  referenceWithFPCR c env initialFPCR

example {base : Address} {a b : Call base} (left : a.Environment) (right : b.Environment)
    (same : SamePublic a.cpu b.cpu) (leftFPCR rightFPCR : BitVec 32) :
    ∃ u v events, FramedSchedule (imageAt base) left modelStep (modelEnvironment left) 0
        ⟨a.cpu, leftFPCR⟩ events ⟨u, leftFPCR⟩ ∧
      FramedSchedule (imageAt base) right modelStep (modelEnvironment right) 0
        ⟨b.cpu, rightFPCR⟩ events ⟨v, rightFPCR⟩ ∧
      events.length ≤ instructionBound ∧ Result a u ∧ Result b v :=
  pairedWithFPCR left right same leftFPCR rightFPCR

end ARM64

namespace RISCV64

example : instructionBound = 16645583 := by decide
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree readGpr)
open BlsG1Uncompress.RISCV64 (callerBytes readPoint)

example : Stateless.Equal specification.requirements := bls_key_validate_point.equal

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 =
      (if (G1.keyValidatePoint (callerBytes c.cpu)).toOption.isSome then 0 else 5) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
      out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.status.trans (upstreamStatus _), h.pc, h.stack, h.gp, h.tp⟩

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out)
    (reject : (G1.keyValidatePoint (callerBytes c.cpu)).toOption = none) (p : Addr)
    (owned : (BlsG1Uncompress.RISCV64.callerOutput c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p :=
  h.frame p (.inr (.inr owned)) (fun hit => c.resources.memory.stackOutput p ⟨hit, owned⟩)
    (.inl (upstreamRejection reject))

example {base : Addr} {c : Call base} (env : c.Environment) (events : List (List Access))
    (out : CPU) (h : SailExecution env events out) (result : specification.result c out) :
    ∃ final, NativeRun env.schedule 0 c.machine c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree c.machine final ∧
      readGpr final 3#5 = readGpr c.machine 3#5 ∧ readGpr final 4#5 = readGpr c.machine 4#5 := by
  obtain ⟨final, run, state, system⟩ := h
  refine ⟨final, run, state, system, ?_, ?_⟩
  · rw [state.regs.gprs, c.state.regs.gprs, result.gp]
  · rw [state.regs.gprs, c.state.regs.gprs, result.tp]

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out)
    (p : G1) (ok : G1.keyValidatePoint (callerBytes c.cpu) = .ok p) :
    readPoint out.mem (c.cpu.reg 11#5) = encodePoint p :=
  h.point _ (upstreamSuccess ok)

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out) (j : Nat)
    (within : j < Image.riscvFetchSuffix.size) :
    UInt8.ofBitVec (out.mem.read8 (base + BitVec.ofNat 64
      (Keccak256.byteLength Image.riscvInstructions + j))) = Image.riscvFetchSuffix[j] := by
  let address := base + BitVec.ofNat 64 (Keccak256.byteLength Image.riscvInstructions + j)
  have inside : (wrapperArea base).Contains address :=
    Crypto.ARM64.Imported.caller_region_contains_offset (wrapperArea base) c.resources.placement.window.noWrap _ (by
      change _ + j < _ + 2
      change j < 2 at within
      omega)
  have shared : (scopeAt base c.cpu).shared address := .inl inside
  have cells := h.frame address (.inl shared)
    (fun hit => c.resources.separated address (.inl hit) shared)
    (.inr (fun hit => c.resources.separated address (.inr hit) shared))
  change UInt8.ofBitVec (out.mem.read8 address) = _
  rw [Arm64.Memory.read8, cells]
  exact c.resources.wrapperSuffix j within

end RISCV64

namespace X86_64

set_option maxRecDepth 130000 in
example : instructionBound false = 11691566 := by decide +kernel

set_option maxRecDepth 130000 in
example : instructionBound true = 8269436 := by decide +kernel
open X86
open BlsG1Uncompress.X86_64 (callerEncoded callerOutput callerPoint)

example : Stateless.Equal specification.requirements := bls_key_validate_point.equal

example {base : Val} (c : Caller base) (env : c.Environment)
    (events : List Crypto.X86_64.Event) (out : Cpu) (h : Scheduled c env events out) :
    Crypto.X86_64.Linked.LinkedSchedule (family c.adx base) c.outer env 0 c.cpu events out :=
  h.1

example {base : Val} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax =
      (if (G1.keyValidatePoint (callerEncoded c.cpu)).toOption.isSome then 0 else 5) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) :=
  ⟨h.functional.status.trans (upstreamStatus _), h.functional.abi.stack, h.functional.abi.returnPC⟩

example {base : Val} (c : Caller base) (out : Cpu) (h : specification.result c out)
    (reject : (G1.keyValidatePoint (callerEncoded c.cpu)).toOption = none) (p : Val)
    (owned : (callerOutput c.cpu).Contains p) :
    out.mem.read p = c.cpu.mem.read p :=
  h.functional.rollback (upstreamRejection reject) p owned

example {base : Val} (c : Caller base) (out : Cpu) (h : specification.result c out)
    (p : G1) (ok : G1.keyValidatePoint (callerEncoded c.cpu) = .ok p) :
    callerPoint c.cpu out = encodePoint p :=
  h.functional.success _ (upstreamSuccess ok)

end X86_64

end Crypto.BlsKeyValidatePoint
