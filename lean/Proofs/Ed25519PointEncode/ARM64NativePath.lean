import Proofs.Ed25519PointEncode.ARM64FPCRCode

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Operation LinkedSchedule)
open Crypto.Poly1305.ARM64 (ScheduledExecution)
open Crypto.ChaCha20.ARM64 (execute)

inductive Executable (base : Word) : Program → Prop where
  | wrapper : Executable base (image base)
  | power : Executable base (Crypto.Ed25519.FePow.ARM64.powerProgram (powerRegion base).base)
  | multiply : Executable base (Crypto.Ed25519.FeMul.ARM64.image (multiplyRegion base).base)
  | freeze : Executable base (Crypto.Ed25519.Freeze.ARM64.image (freezeRegion base).base)

theorem Executable.scalar {base : Word} {program : Program} (selected : Executable base program) :
    allFetchesScalar program = true := by
  cases selected
  · exact encoderAllScalar _
  · exact powerAllScalar _
  · exact multiplyAllScalar _
  · exact freezeAllScalar _

/-- The encoder and its children share one native instruction schedule and tick sequence. -/
inductive NativePath (base : Word) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → State → List InstructionObservation → State → Prop where
  | nil (tick : Nat) (s : State) : NativePath base env tick s [] s
  | step {tick : Nat} {s out : State} {op : Instr} {program : Program}
      {seen : List InstructionObservation}
      (selected : Executable base program)
      (allowed : Operation op)
      (scalar : scalarFPCRNeutral op = true)
      (live : (env.advance tick s).status = .Running)
      (fetch : program.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬ DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : NativePath base env (tick + 1) (execute op (env.advance tick s)) seen out) :
      NativePath base env tick s (instructionObservation op (env.advance tick s) :: seen) out

theorem NativePath.fromLinked {base : Word} {Image : Type} {programs : Image → Program}
    {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick : Nat} {s out : State} {seen : List InstructionObservation}
    (selected : ∀ kind, Executable base (programs kind))
    (run : LinkedSchedule programs env tick s seen out) : NativePath base env tick s seen out := by
  induction run with
  | nil => exact .nil _ _
  | @step _ _ _ _ kind _ form live site fetch global safe _ ih =>
    exact .step (selected kind) form (scalarOfFetch (selected kind).scalar site) live fetch global safe ih

theorem NativePath.fromField {base : Word} {child parent : BorrowScope} {env : BorrowEnvironment parent (fun _ => True)}
    (included : IncludedScope child parent) {start tick : Nat} {s out : State} {program : Program}
    {seen : List InstructionObservation}
    (selected : Executable base program)
    (run : ScheduledExecution program (included.environment env start) tick s seen out) :
    NativePath base env (start + tick) s seen out := by
  induction run with
  | nil => exact .nil _ _
  | step form live fetch global safe _ ih =>
    refine .step selected (.localStep form) (by simp [scalarFPCRNeutral, form]) live fetch global safe ?_
    simpa only [Nat.add_assoc] using ih

theorem NativePath.append {base : Word} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick : Nat} {s mid out : State} {before after : List InstructionObservation}
    (first : NativePath base env tick s before mid)
    (last : NativePath base env (tick + before.length) mid after out) :
    NativePath base env tick s (before ++ after) out := by
  induction first with
  | nil => simpa only [List.length_nil, Nat.add_zero, List.nil_append] using last
  | step selected form scalar live fetch global safe _ ih =>
    refine .step selected form scalar live fetch global safe (ih ?_)
    simpa only [List.length_cons, Nat.add_right_comm] using last

end Crypto.Ed25519.PointEncode.ARM64
