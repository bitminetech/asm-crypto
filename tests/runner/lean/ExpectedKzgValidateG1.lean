import Proofs.KzgValidateG1Equal

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace Crypto.KzgValidateG1

open Crypto.Baseline
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsG1Uncompress (encodePoint)
open EthLib.Cryptography.Bls (Fp G1)
open EthLib.Cryptography.Kzg (validateKzgG1Point)

example (bytes : FieldElement) :
    reference bytes = (validateKzgG1Point bytes).toOption.map encodePoint := rfl

example (bytes : FieldElement) :
    status bytes = (if (validateKzgG1Point bytes).toOption.isSome then 0 else 5) := by
  unfold status reference
  cases validateKzgG1Point bytes <;> rfl

example :
    reference EthLib.Cryptography.Kzg.Constants.G1_POINT_AT_INFINITY = some infinityPoint :=
  (reference_infinity rfl).trans (congrArg some infinity_encoding)

namespace ARM64

open Crypto.BlsG1Uncompress.ARM64 (inputBytes)
open Crypto.BlsKeyValidatePoint.ARM64 (SamePublic)
open Crypto.BlsKeyValidate.ARM64 (FramedSchedule modelStep modelEnvironment)
open Crypto.ARM64.Imported

example : Stateless.Equal specification.requirements := kzg_validate_g1.equal

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out) :
    out.readReg64 .x0 = (if (validateKzgG1Point (inputBytes c.cpu)).toOption.isSome then 0 else 5) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
    out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0 := by
  have value : KzgValidateG1.status (inputBytes c.cpu) =
      (if (validateKzgG1Point (inputBytes c.cpu)).toOption.isSome then 0 else 5) := by
    unfold KzgValidateG1.status reference
    cases validateKzgG1Point (inputBytes c.cpu) <;> rfl
  exact ⟨h.status.trans value, h.pc, h.stack, h.platform⟩

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out)
    (p : G1 Fp) (ok : validateKzgG1Point (inputBytes c.cpu) = .ok p) :
    BlsG1Double.readPoint out.mem (output c.cpu).base = encodePoint p :=
  h.point _ (by simp [reference, ok, Except.toOption])

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out)
    (bad : (validateKzgG1Point (inputBytes c.cpu)).toOption = none)
    (p : Address) (owns : (output c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p :=
  h.frame p (.inr (.inr owns)) (fun hit => c.invocation.outputSeparate p owns (.inr hit))
    (.inl (by simp [reference,bad]))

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

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree readGpr)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes readPoint)

example : Stateless.Equal specification.requirements := kzg_validate_g1.equal

example {base : Addr} {c : Call base} (env : c.Environment) (events : List Event)
    (out : CPU) (h : SailExecution env events out) (result : Result base c.cpu out) :
    ∃ final, Execution env.schedule 0 c.machine c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree c.machine final ∧
      readGpr final 3#5 = readGpr c.machine 3#5 ∧ readGpr final 4#5 = readGpr c.machine 4#5 := by
  obtain ⟨final, run, state, system⟩ := h
  refine ⟨final, run, state, system, ?_, ?_⟩
  · rw [state.regs.gprs, c.state.regs.gprs, result.gp]
  · rw [state.regs.gprs, c.state.regs.gprs, result.tp]

example {base : Addr} (c : Call base) (out : CPU) (h : Result base c.cpu out)
    (p : G1 Fp) (ok : validateKzgG1Point (callerBytes c.cpu) = .ok p) :
    readPoint out.mem (c.cpu.reg 11#5) = encodePoint p :=
  h.point _ (by simp [reference, ok, Except.toOption])

example {base : Addr} (c : Call base) (out : CPU) (h : Result base c.cpu out)
    (bad : (validateKzgG1Point (callerBytes c.cpu)).toOption = none) (p : Addr)
    (owns : (output c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p :=
  h.frame p (.inr (.inr owns)) (fun hit => c.resources.stackOutput p ⟨hit,owns⟩)
    (.inl (by simp [reference,bad]))

example {base : Addr} (c : Call base) (out : CPU) (h : Result base c.cpu out)
    (j : Nat) (inside : j < Image.riscvFetchSuffix.size) :
    UInt8.ofBitVec (out.mem.read8 (base + BitVec.ofNat 64
      (Keccak256.byteLength Image.riscvInstructions + j))) = Image.riscvFetchSuffix[j] := by
  let address := base + BitVec.ofNat 64 (Keccak256.byteLength Image.riscvInstructions + j)
  have within : (wrapperArea base).Contains address :=
    Crypto.ARM64.Imported.caller_region_contains_offset (wrapperArea base) c.resources.placement.window.noWrap _ (by
      change _ + j < _ + 2
      change j < 2 at inside
      omega)
  have shared : (scopeAt base c.cpu).shared address := .inl (.inl within)
  have cells := h.frame address (.inl shared)
    (fun hit => c.resources.separated address (.inl hit) shared)
    (.inr (fun hit => c.resources.separated address (.inr hit) shared))
  change UInt8.ofBitVec (out.mem.read8 address) = _
  rw [Arm64.Memory.read8, cells]
  exact c.resources.wrapperSuffix j inside

end RISCV64

namespace X86_64

open X86
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded callerPoint)

example : Stateless.Equal specification.requirements := kzg_validate_g1.equal

example {base : Val} (c : Caller base) (env : c.Environment)
    (events : List Crypto.X86_64.Event) (out : Cpu) (h : Scheduled c env events out) :
    Crypto.X86_64.Linked.LinkedSchedule (family c.adx base) c.outer env 0 c.cpu events out :=
  h.1

example {base : Val} (c : Caller base) (out : Cpu) (h : CallerResult c out)
    (p : G1 Fp) (ok : validateKzgG1Point (callerEncoded c.cpu) = .ok p) :
    callerPoint c.cpu out = encodePoint p :=
  h.success _ (by simp [reference, ok, Except.toOption])

example {base : Val} (c : Caller base) (out : Cpu) (h : CallerResult c out)
    (bad : (validateKzgG1Point (callerEncoded c.cpu)).toOption = none) (p : Val)
    (owns : (output c.cpu).Contains p) :
    out.mem.read p = c.cpu.mem.read p :=
  h.protectedFrame p (.inr (.inr owns)) (fun hit => c.resources.outputSeparate p ⟨hit,owns⟩)
    (.inl (by simp [reference,bad]))

end X86_64

end Crypto.KzgValidateG1
