import Proofs.Ed25519PointDecode.ARM64DispatchTrace
import Proofs.Ed25519PointDecode.ARM64PowerTrace
import Proofs.Ed25519PointDecode.ARM64ChildAdmission

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.Ed25519.FePow.ARM64 (Call fieldAt)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

inductive FieldTrace (base : BitVec 64) : FieldOperation → State → List InstructionObservation → Prop where
  | mul {s out : State} {events : List InstructionObservation}
      (run : Replay (Crypto.Ed25519.FeMul.ARM64.image (childBase base .mul)) s
          Crypto.Ed25519.FeMul.ARM64.program events out) : FieldTrace base .mul s events
  | add {s out : State} {events : List InstructionObservation}
      (run : Replay (Crypto.Ed25519.Add.ARM64.image (childBase base .add)) s
          Crypto.Ed25519.Add.ARM64.program events out) : FieldTrace base .add s events
  | sub {s out : State} {events : List InstructionObservation}
      (run : Replay (Crypto.Ed25519.Sub.ARM64.image (childBase base .sub)) s
          Crypto.Ed25519.Sub.ARM64.program events out) : FieldTrace base .sub s events
  | freeze {s out : State} {events : List InstructionObservation}
      (run : Replay (Crypto.Ed25519.Freeze.ARM64.image (childBase base .freeze)) s
          Crypto.Ed25519.Freeze.ARM64.program events out) : FieldTrace base .freeze s events
  | pow (c : Call (childBase base .pow)) {out : State} {events : List InstructionObservation}
      (run : LinkedExecution (Crypto.Ed25519.FePow.ARM64.imageAt (childBase base .pow)) c.cpu events out)
      (exit : out.pc = base + 288#64) : FieldTrace base .pow c.cpu events

private theorem publicFour {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (x0 : s.readReg64 .x0 = t.readReg64 .x0) (x1 : s.readReg64 .x1 = t.readReg64 .x1)
    (x2 : s.readReg64 .x2 = t.readReg64 .x2) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    PublicRegisters [0, 1, 2, 30] s t := by
  refine ⟨pc, sp, ?_⟩
  intro r hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact x0
  · exact x1
  · exact x2
  · exact lr

private theorem publicThree {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (x0 : s.readReg64 .x0 = t.readReg64 .x0) (x1 : s.readReg64 .x1 = t.readReg64 .x1)
    (lr : s.readReg64 .lr = t.readReg64 .lr) : PublicRegisters [0, 1, 30] s t := by
  refine ⟨pc, sp, ?_⟩
  intro r hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact x0
  · exact x1
  · exact lr

theorem FieldTrace.paired {base : BitVec 64} {op : FieldOperation} {s t : State}
    {a b : List InstructionObservation}
    (first : FieldTrace base op s a) (second : FieldTrace base op t b)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (lr : s.readReg64 .lr = t.readReg64 .lr)
    (x0 : s.readReg64 .x0 = t.readReg64 .x0) (x1 : s.readReg64 .x1 = t.readReg64 .x1)
    (x2 : op ≠ .freeze → s.readReg64 .x2 = t.readReg64 .x2)
    (resume : op = .pow → s.readReg64 .lr = base + 288#64)
    (exp : op = .pow → fieldAt s (s.readReg64 .x1) = fieldAt t (t.readReg64 .x1)) : a = b := by
  cases first with
  | mul run =>
    cases second with
    | mul other =>
      exact Crypto.Ed25519.FeMul.ARM64.public_trace run other
        (publicFour pc sp x0 x1 (x2 (by decide)) lr)
  | add run =>
    cases second with
    | add other =>
      exact Crypto.Ed25519.Add.ARM64.public_trace run other
        (publicFour pc sp x0 x1 (x2 (by decide)) lr)
  | sub run =>
    cases second with
    | sub other =>
      exact Crypto.Ed25519.Sub.ARM64.public_trace run other
        (publicFour pc sp x0 x1 (x2 (by decide)) lr)
  | freeze run =>
    cases second with
    | freeze other => exact Crypto.Ed25519.Freeze.ARM64.public_trace run other (publicThree pc sp x0 x1 lr)
  | pow call run finish =>
    cases second with
    | pow other otherRun otherFinish =>
      exact powerTrace_paired run otherRun finish otherFinish (resume rfl)
        ⟨sp, x0, x1, exp rfl, x2 (by decide), lr⟩

structure StageTrace (base : BitVec 64) (i : Fin fieldStages.size) (s : FramedCPU)
    (events : List InstructionObservation) : Prop where
  entry : s.cpu.pc = base + BitVec.ofNat 64 (stageAt i).startPC
  child : ∃ front tail,
    FramedReplay (program base) s ((stageAt i).arguments ++ [(stageAt i).callInstruction]) front
      ⟨enterField i s.cpu, s.fpcr⟩ ∧
    FieldTrace base (stageAt i).operation (enterField i s.cpu) tail ∧ events = front ++ tail

private theorem argument_public (i : Fin fieldStages.size) {s t : State} (base : BitVec 64)
    (sp : s.sp = t.sp) (output : i.val = 22 → s.readReg64 .x19 = t.readReg64 .x19)
    (choice : i.val = 19 → s.readReg64 .x21 = t.readReg64 .x21) :
    ((stageAt i).argument .x0).address base s = ((stageAt i).argument .x0).address base t ∧
    ((stageAt i).argument .x1).address base s = ((stageAt i).argument .x1).address base t ∧
    ((stageAt i).operation ≠ .freeze →
      ((stageAt i).argument .x2).address base s = ((stageAt i).argument .x2).address base t) := by
  fin_cases i <;>
    simp (config := {decide := true}) [FieldStage.argument, stageAt, fieldStages, Argument.address, sp] at output choice ⊢
  all_goals simp_all

theorem StageTrace.paired {base : BitVec 64} {i : Fin fieldStages.size} {s t : FramedCPU}
    {a b : List InstructionObservation} (first : StageTrace base i s a) (second : StageTrace base i t b)
    (sp : s.cpu.sp = t.cpu.sp) (output : i.val = 22 → s.cpu.readReg64 .x19 = t.cpu.readReg64 .x19)
    (choice : i.val = 19 → s.cpu.readReg64 .x21 = t.cpu.readReg64 .x21)
    (exp : let p := enterField i s.cpu; let q := enterField i t.cpu
      (stageAt i).operation = .pow → fieldAt p (p.readReg64 .x1) = fieldAt q (q.readReg64 .x1)) : a = b := by
  obtain ⟨firstFront, firstTail, front, body, eq⟩ := first.child
  obtain ⟨secondFront, secondTail, front', body', eq'⟩ := second.child
  have args := fieldStage_arguments_effect i base s.cpu first.entry
  have args' := fieldStage_arguments_effect i base t.cpu second.entry
  obtain ⟨x0, x1, x2⟩ := stageArgument_bindings i base s.cpu first.entry
  obtain ⟨x0', x1', x2'⟩ := stageArgument_bindings i base t.cpu second.entry
  obtain ⟨left, right, dst⟩ := argument_public i base sp output choice
  have resume : ∀ j : Fin fieldStages.size, (stageAt j).operation = .pow → (stageAt j).callPC + 4 = 288 := by
    decide +kernel
  have tail := body.paired body' (args.pc.trans args'.pc.symm) (args.stack.trans (sp.trans args'.stack.symm))
    (args.link.trans args'.link.symm) (x0.trans (left.trans x0'.symm)) (x1.trans (right.trans x1'.symm))
    (fun distinct => (x2 distinct).trans ((dst distinct).trans (x2' distinct).symm))
    (fun pow => args.link.trans (congrArg (fun n => base + BitVec.ofNat 64 n) (resume i pow))) exp
  rw [eq, eq', dispatcher_public i front front' (first.entry.trans second.entry.symm) sp, tail]

end Crypto.Ed25519.PointDecode.ARM64
