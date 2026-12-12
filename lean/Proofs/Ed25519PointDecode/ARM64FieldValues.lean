import Proofs.Ed25519PointDecode.ARM64ChildAdmission
import Proofs.Ed25519PointDecode.LinkedFieldSchedule
import Proofs.Ed25519PointDecode.RISCV64FieldValues

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation)
open Crypto.Ed25519.PointEncode.ARM64 (scalarFPCRNeutral)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open EthLib.Base.ByteOrder (ofLE)

theorem neutralOperation {op : Instr} (safe : scalarFPCRNeutral op = true) : Operation op := by
  simp only [scalarFPCRNeutral, Bool.or_eq_true] at safe
  rcases safe with localOp | special
  · exact .localStep localOp
  · cases op <;> try contradiction
    · exact .call _
    · exact .pure (PureOperation.testBit ..)
    · rename_i width kind dest value count
      cases width <;> cases kind <;> try contradiction
      exact .pure (PureOperation.variableShiftRight64 dest value count)

theorem FramedReplay.toLinked {Images : Type} {images : Images → Program} {s out : FramedCPU}
    {ops : List Instr} {events : List Crypto.ARM64.Imported.InstructionObservation} {tag : Images}
    (path : FramedReplay (images tag) s ops events out) : LinkedExecution images s.cpu events out.cpu := by
  induction path with
  | nil _ live => exact .nil _ live
  | step live declared fetched neutral _ ih => exact .step (neutralOperation neutral) live declared fetched ih

theorem FramedLinked.toLinked {Images : Type} {images : Images → Program} {s out : FramedCPU}
    {events : List Crypto.ARM64.Imported.InstructionObservation}
    (path : FramedLinked images s events out) : LinkedExecution images s.cpu events out.cpu := by
  induction path with
  | nil _ live => exact .nil _ live
  | step allowed live declared fetched _ _ ih => exact .step allowed live declared fetched ih

theorem fieldAt_memory {s t : State} (same : s.mem = t.mem) (address : BitVec 64) :
    fieldAt s address = fieldAt t address := by
  unfold fieldAt
  rw [same]

theorem addFieldValue {base : BitVec 64} {c : Crypto.Ed25519.Add.ARM64.Standard.Invocation base}
    {s out : State} (same : c.cpu.mem = s.mem)
    (result : Crypto.Ed25519.Add.ARM64.Standard.Result c out) :
    fieldAt out (c.cpu.readReg64 .x2) = add (fieldAt s (c.cpu.readReg64 .x0)) (fieldAt s (c.cpu.readReg64 .x1)) := by
  apply RISCV64.exactFieldBytes
  rw [← fieldAt_memory same, ← fieldAt_memory same]
  change _ = ofLE (Crypto.Ed25519.Add.reference _ _)
  rw [Crypto.Ed25519.Add.reference_value]
  exact result.exactRepresentative

theorem subtractFieldValue {base : BitVec 64} {c : Crypto.Ed25519.Sub.ARM64.Standard.Invocation base}
    {s out : State} (same : c.cpu.mem = s.mem)
    (result : Crypto.Ed25519.Sub.ARM64.Standard.Result c out) :
    fieldAt out (c.cpu.readReg64 .x2) = sub (fieldAt s (c.cpu.readReg64 .x0)) (fieldAt s (c.cpu.readReg64 .x1)) := by
  apply RISCV64.exactFieldBytes
  rw [← fieldAt_memory same, ← fieldAt_memory same]
  change _ = ofLE (Crypto.Ed25519.Sub.reference _ _)
  rw [Crypto.Ed25519.Sub.reference_value]
  exact result.exactRepresentative

theorem multiplyFieldValue {base : BitVec 64} {c : Crypto.Ed25519.FeMul.ARM64.Standard.Invocation base}
    {s out : State} (same : c.cpu.mem = s.mem)
    (result : Crypto.Ed25519.FeMul.ARM64.Standard.Result c out) :
    fieldAt out (c.cpu.readReg64 .x2) = mul (fieldAt s (c.cpu.readReg64 .x0)) (fieldAt s (c.cpu.readReg64 .x1)) := by
  rw [← fieldAt_memory same, ← fieldAt_memory same]
  exact result.exactBytes

theorem freezeFieldValue {base : BitVec 64} {c : Crypto.Ed25519.Freeze.ARM64.Standard.Invocation base}
    {s out : State} (same : c.cpu.mem = s.mem)
    (result : Crypto.Ed25519.Freeze.ARM64.Standard.Result c out) :
    fieldAt out (c.cpu.readReg64 .x1) = freeze (fieldAt s (c.cpu.readReg64 .x0)) := by
  apply RISCV64.exactFieldBytes
  rw [← fieldAt_memory same]
  change _ = ofLE (Crypto.Ed25519.Freeze.rfcFreeze _)
  rw [Crypto.Ed25519.Freeze.rfcFreeze_value]
  exact result.fieldValue

theorem powerFieldValue {base : BitVec 64} {c : Crypto.Ed25519.FePow.ARM64.Call base}
    {s out : State} (same : c.cpu.mem = s.mem)
    (result : Crypto.Ed25519.FePow.ARM64.ScheduledResult c out) :
    fieldAt out (c.cpu.readReg64 .x2) =
      Crypto.Ed25519.FePow.foldedReference (fieldAt s (c.cpu.readReg64 .x0)) (fieldAt s (c.cpu.readReg64 .x1)) := by
  rw [← fieldAt_memory same, ← fieldAt_memory same]
  exact result.exact

end Crypto.Ed25519.PointDecode.ARM64
