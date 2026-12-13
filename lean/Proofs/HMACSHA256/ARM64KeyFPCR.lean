import Proofs.HMACSHA256.ARM64Equal

namespace Crypto.HMACSHA256.ARM64

open Crypto.Baseline Crypto.ARM64.Imported

/-- These core instructions have no architectural FPCR operand. The imported
CPU state omits FPCR, so the linked execution carries it explicitly. -/
def fpcrIndependent : Arm64.Instr → Bool
  | .bl _ | .dataProc3 .. | .condSelect .. => true
  | i => Crypto.ARM64.CallFrame.ordinaryScalar i

theorem hmacLocal_fpcrIndependent (i : Arm64.Instr) (allowed : hmacLocal i = true) :
    fpcrIndependent i = true := by
  cases i <;> simpa [fpcrIndependent, hmacLocal, hmacExtra, Crypto.ARM64.CallFrame.ordinaryScalar,
    permittedInstruction] using allowed

inductive FramedKeySchedule (base : Addr) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Crypto.ARM64.CallFrame.State → List InstructionObservation → Crypto.ARM64.CallFrame.State → Prop where
  | nil (tick : Nat) (s : Crypto.ARM64.CallFrame.State) : FramedKeySchedule base env tick s [] s
  | step {tick : Nat} {s out : Crypto.ARM64.CallFrame.State} {p : Arm64.Program} {i : Arm64.Instr}
      {rest : List InstructionObservation}
      (image : LinkedImage base p) (allowed : hmacLocal i = true)
      (independent : fpcrIndependent i = true)
      (live : (env.advance tick s.cpu).status = .Running)
      (fetch : p.fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some i)
      (global : GlobalTail (Arm64.execInstWithSvc Arm64.noSyscalls i (env.advance tick s.cpu)) =
        GlobalTail (env.advance tick s.cpu))
      (safe : ¬ DataRace (observedAccessEvent (instructionObservation i (env.advance tick s.cpu)))
        (env.event tick s.cpu))
      (restRun : FramedKeySchedule base env (tick + 1)
        ⟨Arm64.execInstWithSvc Arm64.noSyscalls i (env.advance tick s.cpu), s.fpcr⟩ rest out) :
      FramedKeySchedule base env tick s (instructionObservation i (env.advance tick s.cpu) :: rest) out

theorem FramedKeySchedule.project {base scope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s events out} (run : FramedKeySchedule base env tick s events out) :
    ScheduledExecution base env tick s.cpu events out.cpu ∧ out.fpcr = s.fpcr := by
  induction run with
  | nil => exact ⟨.nil _ _, rfl⟩
  | step image allowed _ live fetch global safe _ ih =>
    exact ⟨.step image allowed live fetch global safe ih.1, ih.2⟩

theorem ScheduledExecution.frameFPCR {base scope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s events out} (run : ScheduledExecution base env tick s events out) (fpcr : BitVec 32) :
    FramedKeySchedule base env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step image allowed live fetch global safe _ ih =>
    exact .step image allowed (hmacLocal_fpcrIndependent _ allowed) live fetch global safe ih

theorem hmac_key.framed {base : Addr} (call : KeyInvocation base)
    (env : NativeEnvironment (keyBorrow base call.state call.extent) call.state) (fpcr : BitVec 32) :
    ∃ out events, FramedKeySchedule base env.schedule 0 ⟨call.state, fpcr⟩ events out ∧
      out.fpcr = fpcr ∧ keyResult base call out.cpu ∧ events.length ≤ keyStepBound call.input.bytes.size := by
  obtain ⟨out, obs, run, sp, pc, live, status, platform, regs, bytes, frame, _, trace⟩ :=
    key_execution_concurrent call.caller env
  exact ⟨⟨out, fpcr⟩, obs, run.frameFPCR fpcr, rfl,
    ⟨sp, pc, live, status, platform, regs, bytes, frame⟩, key_trace_step_bound trace⟩

end Crypto.HMACSHA256.ARM64
