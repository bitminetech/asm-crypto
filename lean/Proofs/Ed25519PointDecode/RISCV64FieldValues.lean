import Proofs.Ed25519PointDecode.RISCV64PrefixAdmission
import Proofs.Ed25519PointDecode.FieldCalls

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)

theorem fieldAt_memory {s t : CPU} (same : s.mem = t.mem) (p : Addr) :
    fieldAt s p = fieldAt t p := by
  unfold fieldAt Crypto.X25519.Add.RISCV64.memoryWords
  rw [same]

theorem exactFieldBytes {a b : PointEncode.Encoding} (h : ofLE a = ofLE b) : a = b := by
  simpa only [toLE_ofLE] using congrArg (toLE 32) h

theorem addFieldValue {base : Addr} {c : Crypto.Ed25519.Add.RISCV64.Standard.Invocation base}
    {s out : CPU} (same : c.cpu.mem = s.mem)
    (result : Crypto.Ed25519.Add.RISCV64.Standard.Result c out) :
    fieldAt out (c.cpu.reg 12#5) = add (fieldAt s (c.cpu.reg 10#5)) (fieldAt s (c.cpu.reg 11#5)) := by
  apply exactFieldBytes
  rw [← fieldAt_memory same, ← fieldAt_memory same]
  change ofLE (fieldAt out (c.cpu.reg 12#5)) =
    ofLE (Crypto.Ed25519.Add.reference (fieldAt c.cpu (c.cpu.reg 10#5)) (fieldAt c.cpu (c.cpu.reg 11#5)))
  rw [Crypto.Ed25519.Add.reference_value]
  exact result.exactRepresentative

theorem subtractFieldValue {base : Addr} {c : Crypto.Ed25519.Sub.RISCV64.Standard.Invocation base}
    {s out : CPU} (same : c.cpu.mem = s.mem)
    (result : Crypto.Ed25519.Sub.RISCV64.Standard.Result c out) :
    fieldAt out (c.cpu.reg 12#5) = sub (fieldAt s (c.cpu.reg 10#5)) (fieldAt s (c.cpu.reg 11#5)) := by
  apply exactFieldBytes
  rw [← fieldAt_memory same, ← fieldAt_memory same]
  change ofLE (fieldAt out (c.cpu.reg 12#5)) =
    ofLE (Crypto.Ed25519.Sub.reference (fieldAt c.cpu (c.cpu.reg 10#5)) (fieldAt c.cpu (c.cpu.reg 11#5)))
  rw [Crypto.Ed25519.Sub.reference_value]
  exact result.exactRepresentative

theorem multiplyFieldValue {base : Addr} {c : Crypto.Ed25519.FeMul.RISCV64.Standard.Invocation base}
    {s out : CPU} (same : c.cpu.mem = s.mem)
    (result : Crypto.Ed25519.FeMul.RISCV64.Standard.Result c out) :
    fieldAt out (c.cpu.reg 12#5) = mul (fieldAt s (c.cpu.reg 10#5)) (fieldAt s (c.cpu.reg 11#5)) := by
  rw [← fieldAt_memory same, ← fieldAt_memory same]
  exact result.exactBytes

theorem freezeFieldValue {base : Addr} {c : Crypto.Ed25519.Freeze.RISCV64.Standard.Invocation base}
    {s out : CPU} (same : c.cpu.mem = s.mem)
    (result : Crypto.Ed25519.Freeze.RISCV64.Standard.Result c out) :
    fieldAt out (c.cpu.reg 11#5) = freeze (fieldAt s (c.cpu.reg 10#5)) := by
  apply exactFieldBytes
  rw [← fieldAt_memory same]
  change ofLE (fieldAt out (c.cpu.reg 11#5)) =
    ofLE (Crypto.Ed25519.Freeze.rfcFreeze (fieldAt c.cpu (c.cpu.reg 10#5)))
  rw [Crypto.Ed25519.Freeze.rfcFreeze_value]
  exact result.fieldValue


def resultBytes (op : FieldOperation) (a b : PointEncode.Encoding) : PointEncode.Encoding :=
  match op with
  | .mul => mul a b
  | .add => add a b
  | .sub => sub a b
  | .pow => Crypto.Ed25519.FePow.foldedReference a b
  | .freeze => freeze a

theorem resultBytes_congr (op : FieldOperation) (a b c d : PointEncode.Encoding)
    (left : a = b) (right : op ≠ .freeze → c = d) :
    resultBytes op a c = resultBytes op b d := by
  subst b
  by_cases h : op = .freeze
  · subst op
    rfl
  · rw [right h]

theorem resultBytes_eval (stage : FieldStage) (fields : Fields PointEncode.Encoding) (selected : Nat) :
    resultBytes stage.call (Argument.value fieldOperations fields selected (stage.arg 10#5))
      (Argument.value fieldOperations fields selected (stage.arg 11#5)) =
      stage.fieldResult fieldOperations fields selected := by
  cases stage
  rename_i call _ _ _
  cases call <;> rfl

set_option maxHeartbeats 1000000 in
theorem nativeFieldResult {base : Addr} {s out : CPU} {i : Fin candidateStages.size}
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (fields : Fields PointEncode.Encoding) (selected : Nat)
    (left : fieldAt s (((stageAt i).arg 10#5).address base s) =
      ((stageAt i).arg 10#5).value fieldOperations fields selected)
    (right : (stageAt i).call ≠ .freeze → fieldAt s (((stageAt i).arg 11#5).address base s) =
      ((stageAt i).arg 11#5).value fieldOperations fields selected)
    (value :
      let entry := childEntry s i
      fieldAt out (destination entry (stageAt i).call) = resultBytes (stageAt i).call
        (fieldAt s (entry.reg 10#5)) (fieldAt s (entry.reg 11#5))) :
    fieldAt out ((stageAt i).writeSlot.address base s) =
      (stageAt i).fieldResult fieldOperations fields selected := by
  obtain ⟨a, b, dst⟩ := stage_input_binding base s i pc
  change (childEntry s i).reg 10#5 = _ at a
  change (childEntry s i).reg 11#5 = _ at b
  change (stageAt i).call ≠ .freeze → (childEntry s i).reg 12#5 = _ at dst
  dsimp only at value
  rw [a, b] at value
  have placed : destination (childEntry s i) (stageAt i).call =
      (stageAt i).writeSlot.address base s := by
    unfold destination FieldStage.writeSlot
    by_cases isFreeze : (stageAt i).call = .freeze
    · simp only [isFreeze, if_pos]
      exact b
    · simp only [isFreeze]
      exact dst isFreeze
  rw [placed] at value
  exact value.trans ((resultBytes_congr _ _ _ _ _ left right).trans (resultBytes_eval _ _ _))

end Crypto.Ed25519.PointDecode.RISCV64
