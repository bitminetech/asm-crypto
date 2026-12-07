import Proofs.Ed25519PublicKey.ARM64PointFieldEffect
import Proofs.Poly1305.ARM64MacTraceModel
import Proofs.Ed25519PublicKey.ARM64LinkedPointPath

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine_permitted)
open Crypto.Ed25519.PublicKey.RISCV64 (DataArg FieldOperation PointCall PointOperation)
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)

theorem fieldCallee_tracePublic {base : Word} {s t u v : Arm64.State}
    {events more : List InstructionObservation} (op : FieldOperation)
    (left : Replay (fieldProgram op base) s (fieldOperations op) events u)
    (right : Replay (fieldProgram op base) t (fieldOperations op) more v)
    (same : PublicRegisters [0#5, 1#5, 2#5, 30#5] s t) : events = more := by
  cases op
  · have image : fieldProgram .add base = Crypto.X25519.Add.ARM64.image base :=
      congrArg (fun bytes => routineImage bytes base) fieldImages_checked.1
    rw [image] at left right
    exact Crypto.X25519.Add.ARM64.public_trace left right same
  · have image : fieldProgram .sub base = Crypto.Curve25519Sub.ARM64.image base :=
      congrArg (fun bytes => routineImage bytes base) fieldImages_checked.2.1
    rw [image] at left right
    exact Crypto.Curve25519Sub.ARM64.public_trace left right same
  · have image : fieldProgram .mul base = Crypto.X25519.Mul.ARM64.image base :=
      congrArg (fun bytes => routineImage bytes base) fieldImages_checked.2.2.1
    rw [image] at left right
    exact Crypto.X25519.Mul.ARM64.public_trace left right same

private theorem sameFieldArgument {s t : Arm64.State} (arg : Crypto.Ed25519.PublicKey.RISCV64.DataArg)
    (stack : s.sp = t.sp) (dst : s.readReg64 .x19 = t.readReg64 .x19) :
    fieldArgument arg s = fieldArgument arg t := by
  cases arg <;> simp [fieldArgument, stack, dst]

set_option maxRecDepth 8192 in
theorem pointCall_publicRegisters (op : PointOperation) (i : Fin (pointCallList op).length)
    {base s t} (left : PointCallAccess op i base s) (right : PointCallAccess op i base t)
    (stack : s.sp = t.sp) (dst : s.readReg64 .x19 = t.readReg64 .x19) :
    PublicRegisters [0#5, 1#5, 2#5, 30#5] (fieldCalled op i s) (fieldCalled op i t) := by
  let call := callAt op i
  let d := BitVec.ofNat 64 (fieldTarget op call.operation) - BitVec.ofNat 64 (callSite op i.val)
  let a := fieldCallSiteCpu op i s
  let b := fieldCallSiteCpu op i t
  have atCall : a.pc = b.pc := left.site.trans right.site.symm
  have head := pointFieldInput op i s
  have tail := pointFieldInput op i t
  have returnAddress : (fieldCalled op i s).readReg64 .lr = (fieldCalled op i t).readReg64 .lr :=
    (linkedBranch_effect a d).link.trans ((congrArg (· + 4#64) atCall).trans (linkedBranch_effect b d).link.symm)
  have atFunction : (fieldCalled op i s).pc = (fieldCalled op i t).pc :=
    (linkedBranch_effect a d).target.trans ((congrArg (· + d) atCall).trans (linkedBranch_effect b d).target.symm)
  refine ⟨atFunction, head.stack.trans (stack.trans tail.stack.symm), ?_⟩
  intro j used
  simp only [List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  · exact head.dst.trans ((sameFieldArgument call.destination stack dst).trans tail.dst.symm)
  · exact head.left.trans ((sameFieldArgument call.left stack dst).trans tail.left.symm)
  · have rhs : rightArgument call s = rightArgument call t := by
      unfold rightArgument
      split
      · exact sameFieldArgument _ stack dst
      · rw [left.here, right.here]
    exact head.right.trans (rhs.trans tail.right.symm)
  · exact returnAddress

set_option maxRecDepth 8192 in
theorem pointCallCallee_tracePublic (op : PointOperation) (i : Fin (pointCallList op).length)
    {base s t} (left : PointCallAccess op i base s) (right : PointCallAccess op i base t)
    (stack : s.sp = t.sp) (dst : s.readReg64 .x19 = t.readReg64 .x19) :
    let call := callAt op i
    let text := fieldProgram call.operation (base + BitVec.ofNat 64 (fieldTarget op call.operation))
    ∃ events,
      Replay text (fieldCalled op i s) (fieldOperations call.operation) events (fieldCallReturned op i s) ∧
      Replay text (fieldCalled op i t) (fieldOperations call.operation) events (fieldCallReturned op i t) := by
  obtain ⟨before, first⟩ := (pointCall_replays op i base s left).callee
  obtain ⟨after, second⟩ := (pointCall_replays op i base t right).callee
  have equal := fieldCallee_tracePublic (callAt op i).operation first second
    (pointCall_publicRegisters op i left right stack dst)
  exact ⟨before, first, equal.symm ▸ second⟩

private def noAccess (pc sp : Word) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, []⟩

private theorem arg_observation (s : Arm64.State) (arg : DataArg) (i : Fin 3) :
    instructionObservation (prepareAddress arg (callArgumentReg i)) s = noAccess s.pc s.sp := by
  cases arg with
  | stack off => fin_cases i <;> rfl
  | result off => cases off <;> fin_cases i <;> rfl

private theorem pointArgs_observations (s : Arm64.State) (call : PointCall) :
    decodedEvents (pointArgs call) s =
      [noAccess s.pc s.sp, noAccess (s.pc + 4#64) s.sp, noAccess (s.pc + 4#64 + 4#64) s.sp] := by
  let cpuA := runDecoded [prepareAddress call.destination .x0] s
  let cpuB := runDecoded [prepareAddress call.left .x1] cpuA
  let third := match call.right with
    | .data p => prepareAddress p .x2
    | .twiceCoefficient => .adr false .x2 2744#64
  have first := singleFieldArgument call.destination s ⟨0, by decide⟩
  have second := singleFieldArgument call.left cpuA ⟨1, by decide⟩
  have e0 : instructionObservation (prepareAddress call.destination .x0) s = noAccess s.pc s.sp :=
    arg_observation s call.destination 0
  have e1 : instructionObservation (prepareAddress call.left .x1) cpuA = noAccess cpuA.pc cpuA.sp :=
    arg_observation cpuA call.left 1
  have e2 : instructionObservation third cpuB = noAccess cpuB.pc cpuB.sp := by
    unfold third
    cases call.right
    · exact arg_observation cpuB _ 2
    · rfl
  change [instructionObservation (prepareAddress call.destination .x0) s,
    instructionObservation (prepareAddress call.left .x1) cpuA, instructionObservation third cpuB] = _
  rw [e0, e1, e2, show cpuB.pc = cpuA.pc + 4#64 from second.pc,
    show cpuA.pc = s.pc + 4#64 from first.pc, show cpuB.sp = cpuA.sp from second.sp,
    show cpuA.sp = s.sp from first.sp]

private theorem observedCall_eq (signed : Word) {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (.bl signed) s = instructionObservation (.bl signed) t := by
  change (⟨s.pc, s.pc + signed, s.sp, s.sp, []⟩ : InstructionObservation) = ⟨t.pc, t.pc + signed, t.sp, t.sp, []⟩
  rw [pc, sp]

private theorem linkedAllowed {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i member
  simp [linkedInstruction, List.all_eq_true.mp forms i member]

set_option maxRecDepth 8192 in
theorem pointCall_linkedTracePublic_count (op : PointOperation) (i : Fin (pointCallList op).length)
    {base s t} (left : PointCallAccess op i base s) (right : PointCallAccess op i base t)
    (stack : s.sp = t.sp) (dst : s.readReg64 .x19 = t.readReg64 .x19) :
    ∃ events, LinkedReplay s events (fieldCallReturned op i s) ∧
      LinkedReplay t events (fieldCallReturned op i t) ∧ events.length ≤ 4096 := by
  obtain ⟨events, one, two⟩ := pointCallCallee_tracePublic op i left right stack dst
  have p := pointCall_replays op i base s left
  have q := pointCall_replays op i base t right
  obtain ⟨beforeA, a⟩ := p.args
  obtain ⟨beforeB, b⟩ := q.args
  let call := callAt op i
  have samePC := left.here.trans right.here.symm
  have argsEq : beforeA = beforeB := by
    rw [a.decoded_events, b.decoded_events, pointArgs_observations, pointArgs_observations, samePC, stack]
  have liveA := pointArgs_effect call s
  have liveB := pointArgs_effect call t
  have siteSP : (fieldCallSiteCpu op i s).sp = (fieldCallSiteCpu op i t).sp :=
    liveA.stack.trans (stack.trans liveB.stack.symm)
  have sitePC := left.site.trans right.site.symm
  let branch := fieldBranch op i.val call
  have branchEq : instructionObservation branch (fieldCallSiteCpu op i s) =
      instructionObservation branch (fieldCallSiteCpu op i t) := observedCall_eq _ sitePC siteSP
  have argForms := linkedAllowed (checkStraightLine_permitted (pointCall_exact op i).1)
  have blForms : ([branch] : List Arm64.Instr).all linkedInstruction = true := by
    simp [branch, fieldBranch, linkedInstruction, linkedControl]
  have allFields (op : FieldOperation) : (fieldOperations op).all linkedInstruction = true := by
    cases op <;> decide +kernel
  have traceA := ((LinkedReplay.from a argForms).append (LinkedReplay.from p.branch blForms)).append
    (LinkedReplay.from one (allFields call.operation))
  have traceB := ((LinkedReplay.from b argForms).append (LinkedReplay.from q.branch blForms)).append
    (LinkedReplay.from two (allFields call.operation))
  rw [← argsEq, ← branchEq] at traceB
  refine ⟨_, traceA, traceB, ?_⟩
  have arguments : ∀ j : Fin (pointCallList op).length, (pointArgs (callAt op j)).length ≤ 15 := by
    cases op <;> decide +kernel
  have leaf : ∀ f : FieldOperation, (fieldOperations f).length ≤ 4080 := by
    intro f
    cases f <;> decide +kernel
  have x := arguments i
  have y := leaf (callAt op i).operation
  simp only [List.length_append, a.decoded_events, one.decoded_events, decodedEvents_length, List.length_cons, List.length_nil]
  omega

set_option maxRecDepth 8192 in
theorem pointCall_linkedTracePublic (op : PointOperation) (i : Fin (pointCallList op).length)
    {base s t} (left : PointCallAccess op i base s) (right : PointCallAccess op i base t)
    (stack : s.sp = t.sp) (dst : s.readReg64 .x19 = t.readReg64 .x19) :
    ∃ events, LinkedReplay s events (fieldCallReturned op i s) ∧
      LinkedReplay t events (fieldCallReturned op i t) := by
  obtain ⟨events, ps, pt, _⟩ := pointCall_linkedTracePublic_count op i left right stack dst
  exact ⟨events, ps, pt⟩

end Crypto.Ed25519.PublicKey.ARM64
