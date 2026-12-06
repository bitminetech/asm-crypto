import Proofs.Ed25519PublicKey.ARM64FieldArguments

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation PointCall)
open Crypto.Reference.SHA512Block (Word)

private def keepCallArg (r : Arm64.Reg) : Prop := r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x19 ∨ r = .sp

private theorem linked_keeps (s : Arm64.State) (disp : Word) (r : Arm64.Reg) (keep : keepCallArg r) :
    (runDecoded [.bl disp] s).readReg64 r = s.readReg64 r := by
  rcases keep with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.State.writeReg64,
      Arm64.State.readReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem linked_memory (s : Arm64.State) (disp : Word) :
    (runDecoded [.bl disp] s).mem = s.mem := rfl

structure PointCallInputView (call : PointCall) (s called : Arm64.State) : Prop where
  dst : called.readReg64 .x0 = fieldArgument call.destination s
  left : called.readReg64 .x1 = fieldArgument call.left s
  right : called.readReg64 .x2 = rightArgument call s
  stack : called.sp = s.sp
  result : called.readReg64 .x19 = s.readReg64 .x19
  memory : called.mem = s.mem

set_option maxRecDepth 8192 in
theorem pointFieldInput (op : PointOperation) (i : Fin (pointCallList op).length) (s : Arm64.State) :
    PointCallInputView (callAt op i) s (fieldCalled op i s) := by
  let call := callAt op i
  let arguments := fieldCallSiteCpu op i s
  let disp := BitVec.ofNat 64 (fieldTarget op call.operation) - BitVec.ofNat 64 (callSite op i.val)
  let called := fieldCalled op i s
  have stable (r : Arm64.Reg) (keep : keepCallArg r) : called.readReg64 r = arguments.readReg64 r :=
    linked_keeps arguments disp r keep
  have args := pointArgs_effect call s
  have rsp : called.sp = arguments.sp := stable .sp (.inr (.inr (.inr (.inr rfl))))
  exact ⟨(stable .x0 (.inl rfl)).trans args.destination, (stable .x1 (.inr (.inl rfl))).trans args.left,
    (stable .x2 (.inr (.inr (.inl rfl)))).trans args.right, rsp.trans args.stack,
    (stable .x19 (.inr (.inr (.inr (.inl rfl))))).trans args.result,
    (linked_memory arguments disp).trans args.memory⟩

structure PointFieldView (call : PointCall) (s out : Arm64.State) : Prop where
  value : fieldReference call.operation (fieldAt s (fieldArgument call.left s)) (fieldAt s (rightArgument call s))
    (fieldAt out (fieldArgument call.destination s))
  stack : out.sp = s.sp
  result : out.readReg64 .x19 = s.readReg64 .x19
  outside : ∀ p, 32 ≤ (p - fieldArgument call.destination s).toNat →
    (call.operation = .mul → 64 ≤ (p - (s.sp - 64#64)).toNat) → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointField_result (op : PointOperation) (i : Fin (pointCallList op).length) (s : Arm64.State)
    (access : FieldAccess (callAt op i).operation (fieldCalled op i s)) :
    PointFieldView (callAt op i) s (fieldCallReturned op i s) := by
  let call := callAt op i
  let mid := fieldCalled op i s
  have args := pointFieldInput op i s
  have ran := field_result call.operation mid access
  refine ⟨?_, ran.stack.trans args.stack, (ran.keeps.regs 19#5 (by decide)).trans args.result, ?_⟩
  · have value := ran.value
    rw [show mid.readReg64 .x1 = _ from args.left, show mid.readReg64 .x2 = _ from args.right,
      show mid.readReg64 .x0 = _ from args.dst] at value
    unfold fieldAt at value ⊢
    rw [show mid.mem = s.mem from args.memory] at value
    exact value
  · intro p apart stack
    have kept := field_outside call.operation mid access p (by rw [show mid.readReg64 .x0 = _ from args.dst]; exact apart)
      (fun h => by rw [Crypto.X25519.Mul.ARM64.scratch, show mid.sp = _ from args.stack]; exact stack h)
    exact kept.trans (congrArg (fun m : Arm64.Memory => m.cells p) args.memory)

end Crypto.Ed25519.PublicKey.ARM64
