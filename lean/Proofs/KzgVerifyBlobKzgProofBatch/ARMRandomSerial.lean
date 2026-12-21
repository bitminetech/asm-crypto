import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomStage
import Proofs.KzgChallenge.ARMSha
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash
open Crypto.Baseline (BorrowScope Authority Address)
open Crypto.HMACSHA256.ARM64 (ShaCallResult)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported
def scalarImage (base : Address) (_ : Unit) := program base

private theorem rawWords
    (base : BitVec 64) (words : List (BitVec 32)) (s out : Arm64.State)
    (trace : List InstructionObservation)
    (observed : runWordsObserved words s = some (out, trace)) (running : out.status = .Running)
    (loaded : (program base).CodeLoaded s.mem)
    (permitted : PermittedWords words)
    (path : StaticPath base words s) :
    LinkedExecution (scalarImage base) s trace out := by
  induction words generalizing s trace with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj observed)
    exact .nil _ running
  | cons word rest ih =>
    cases decoded : Arm64.decode word with
    | none => simp [runWordsObserved, decoded] at observed
    | some op =>
      let next := Arm64.execInstWithSvc Arm64.noSyscalls op s
      cases tail : runWordsObserved rest next with
      | none =>
        have impossible : runWordsObserved (word :: rest) s = none := by
          simp only [runWordsObserved, decoded, Bind.bind, Option.bind]
          change (runWordsObserved rest next).bind _ = none
          rw [tail]
          rfl
        rw [impossible] at observed
        cases observed
      | some actual =>
        obtain ⟨after, events⟩ := actual
        have combined : runWordsObserved (word :: rest) s =
            some (after, instructionObservation op s :: events) := by
          simp only [runWordsObserved, decoded, Bind.bind, Option.bind]
          change (runWordsObserved rest next).bind _ = _
          rw [tail]
          rfl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (combined.symm.trans observed))
        simp only [StaticPath, decoded] at path
        have allowed := permitted _ List.mem_cons_self op decoded
        have executed := fetch_observed_raw_execution rest next after events tail
        have nextRunning := runWords_running_before rest next after permitted.tail executed running
        have step : Crypto.ARM64.Linked.Operation op := .localStep
          (by simp [Crypto.Poly1305.ARM64.localInstruction, allowed])
        have site : (program base).fetch s.pc = some op := path.1
        have actualFetch := loaded_fetch_of_fetch loaded site
        have nextLoaded : (program base).CodeLoaded next.mem :=
          permitted_codeLoaded op allowed s loaded
        have restRun := ih next events tail nextLoaded permitted.tail path.2
        exact LinkedExecution.step (imageAt := scalarImage base) (routine := ())
          step (permitted_running_before op allowed s nextRunning) site actualFetch restRun

theorem shaLinked {base : BitVec 64} {s out : Arm64.State}
    {message : Crypto.Reference.ByteList} {trace : List InstructionObservation}
    (call : ShaCallResult base s out message trace) :
    LinkedExecution (scalarImage base) s trace out := by
  obtain ⟨extent, entry⟩ := call.caller
  have inputs := caller_entry_inputs _ s message extent entry
  have observed := fetch_observed_raw_execution _ _ _ _ call.trace
  exact rawWords base _ s out trace call.trace call.running
    entry.loaded (whole_call_permitted _)
    (whole_call_staticPath _ s message.bytes inputs out observed call.running)

theorem reduced {base : Address} {s t : Arm64.State} {g : Reduction.Grant base s} {e}
    (run : Reduction.Run g e t) : LinkedExecution (Crypto.Kzg.FrFromDigest.ARM64.imageAt base) s e t :=
  Crypto.Kzg.Challenge.ARM64.Digest.Execution.path run

#print axioms shaLinked
#print axioms reduced
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash
