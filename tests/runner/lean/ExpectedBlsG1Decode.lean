import Proofs.BlsG1DecodeEqual

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1Decode

open Crypto.Baseline
open BlsFpNeg (FieldElement)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (G1)
open EthLib.Cryptography.Bls.Exports (decodeG1Export)

private theorem exportStatus (bytes : FieldElement) :
    status bytes = if (decodeG1Export (packBytes bytes)).toOption.isSome then 0 else 10 := by
  rw [status, export_agrees]
  unfold reference
  cases decoded bytes <;> rfl

private theorem exportPoint (bytes : FieldElement) (point : BlsG1Neg.Point)
    (ok : reference bytes = some point) :
    (decodeG1Export (packBytes bytes)).toOption =
      some (packBytes (G1.compress (BlsG1Double.decode point))) ∧ BlsG1Neg.Valid point := by
  rw [export_agrees]
  unfold reference at ok
  cases h : decoded bytes with
  | none => simp [h] at ok
  | some p =>
    simp [h] at ok
    subst point
    simp [decode_encode, canonical]

example {bytes : FieldElement} {point : BlsG1Neg.Point} (ok : reference bytes = some point) :
    BlsG1Double.onCurve (BlsG1Double.decode point) ∧
      G1.inSubgroup (BlsG1Double.decode point) = true := by
  rw [reference_compose] at ok
  cases parsed : BlsG1Uncompress.reference bytes with
  | none => simp [parsed] at ok
  | some p =>
    simp [parsed] at ok
    obtain ⟨rfl, member⟩ := ok
    exact ⟨(uncompress_point_valid parsed).2, member⟩

namespace ARM64

example : instructionBound = 8559304 := by decide
open BlsG1Uncompress.ARM64 (inputBytes)

example : Stateless.Equal specification.requirements := bls_g1_decode.equal

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out) :
    out.readReg64 .x0 =
      (if (decodeG1Export (packBytes (inputBytes c.cpu))).toOption.isSome then 0 else 10) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status.trans (exportStatus _), h.pc, h.stack⟩

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out)
    (reject : reference (inputBytes c.cpu) = none) (p : Address)
    (owned : (outputPoint c.cpu).Contains p) (outside : ¬ (stack c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p :=
  h.frame p (.inr (.inr owned)) outside (.inl reject)

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out)
    (p : BlsG1Neg.Point) (ok : reference (inputBytes c.cpu) = some p) :
    (decodeG1Export (packBytes (inputBytes c.cpu))).toOption =
      some (packBytes (G1.compress
        (BlsG1Double.decode (BlsG1Double.readPoint out.mem (outputPoint c.cpu).base)))) ∧
    BlsG1Neg.Valid (BlsG1Double.readPoint out.mem (outputPoint c.cpu).base) := by
  rw [h.output p ok]
  exact exportPoint _ _ ok

end ARM64

namespace RISCV64

example : instructionBound = 16645549 := by decide
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
open BlsG1Uncompress.RISCV64 (callerBytes readPoint)

example : Stateless.Equal specification.requirements := bls_g1_decode.equal

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 =
      (if (decodeG1Export (packBytes (callerBytes c.cpu))).toOption.isSome then 0 else 10) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
      out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.status.trans (exportStatus _), h.pc, h.stack, h.gp, h.tp⟩

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out)
    (reject : reference (callerBytes c.cpu) = none) (p : Addr)
    (owned : (BlsG1Uncompress.RISCV64.callerOutput c.cpu).Contains p)
    (outside : ¬ (fullStack c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p :=
  h.frame p (.inr (.inr owned)) outside (.inl reject)

example {base : Addr} {c : Call base} (env : c.Environment) (events : List (List Access))
    (out : CPU) (h : SailExecution env events out) :
    ∃ final, NativeRun env.schedule 0 c.machine c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree c.machine final := h

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out)
    (p : BlsG1Neg.Point) (ok : reference (callerBytes c.cpu) = some p) :
    (decodeG1Export (packBytes (callerBytes c.cpu))).toOption =
      some (packBytes (G1.compress (BlsG1Double.decode (readPoint out.mem (c.cpu.reg 11#5))))) ∧
    BlsG1Neg.Valid (readPoint out.mem (c.cpu.reg 11#5)) := by
  rw [h.point p ok]
  exact exportPoint _ _ ok

end RISCV64

namespace X86_64

set_option maxRecDepth 130000 in
example : instructionBound false = 11691550 := by decide +kernel

set_option maxRecDepth 130000 in
example : instructionBound true = 8269420 := by decide +kernel
open X86
open BlsG1Uncompress.X86_64 (callerEncoded callerOutput callerPoint)

example : Stateless.Equal specification.requirements := bls_g1_decode.equal

example {base : Val} (c : Caller base) (env : c.Environment)
    (events : List Crypto.X86_64.Event) (out : Cpu) (h : Scheduled c env events out) :
    Crypto.X86_64.Linked.LinkedSchedule (family c.adx base) c.outer env 0 c.cpu events out :=
  h.1

example {base : Val} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax =
      (if (decodeG1Export (packBytes (callerEncoded c.cpu))).toOption.isSome then 0 else 10) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) :=
  ⟨h.functional.status.trans (exportStatus _), h.functional.abi.stack, h.functional.abi.returnPC⟩

example {base : Val} (c : Caller base) (out : Cpu) (h : specification.result c out)
    (reject : reference (callerEncoded c.cpu) = none) (p : Val)
    (owned : (callerOutput c.cpu).Contains p) :
    out.mem.read p = c.cpu.mem.read p :=
  h.functional.rollback reject p owned

example {base : Val} (c : Caller base) (out : Cpu) (h : specification.result c out)
    (p : BlsG1Neg.Point) (ok : reference (callerEncoded c.cpu) = some p) :
    (decodeG1Export (packBytes (callerEncoded c.cpu))).toOption =
      some (packBytes (G1.compress (BlsG1Double.decode (callerPoint c.cpu out)))) ∧
    BlsG1Neg.Valid (callerPoint c.cpu out) := by
  rw [h.functional.success p ok]
  exact exportPoint _ _ ok

end X86_64

end Crypto.BlsG1Decode
