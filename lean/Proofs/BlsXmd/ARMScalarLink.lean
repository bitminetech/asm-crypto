import Proofs.BlsXmd.ARMCalls
import Proofs.HMACSHA256.ARM64ShaEntry
import Proofs.HMACSHA256.ARM64NativeExecution

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ShaCallResult)

variable {α : Type} {text : α → Program} {sha : α}

set_option maxHeartbeats 4000000 in
private theorem sha_words_in_linked_image
    (base : BitVec 64) (binding : text sha = Crypto.ARM64.Imported.program base)
    (words : List (BitVec 32)) (s out : Arm64.State)
    (trace : List InstructionObservation)
    (observed : runWordsObserved words s = some (out, trace)) (running : out.status = .Running)
    (loaded : (text sha).CodeLoaded s.mem)
    (permitted : PermittedWords words)
    (path : StaticPath base words s) :
    LinkedExecution (text) s trace out := by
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
        have admitted := permitted _ List.mem_cons_self op decoded
        have executed := fetch_observed_raw_execution rest next after events tail
        have nextRunning := runWords_running_before rest next after permitted.tail executed running
        have step : Crypto.ARM64.Linked.Operation op := .localStep
          (by simp [Crypto.Poly1305.ARM64.localInstruction, admitted])
        have site : (text sha).fetch s.pc = some op := by
          simpa only [binding] using path.1
        have actualFetch := loaded_fetch_of_fetch loaded site
        have nextLoaded : (text sha).CodeLoaded next.mem :=
          permitted_codeLoaded op admitted s loaded
        have restRun := ih next events tail nextLoaded permitted.tail path.2
        exact LinkedExecution.step (imageAt := text) (routine := sha)
          step (permitted_running_before op admitted s nextRunning) site actualFetch restRun

theorem scalar_linked {base : BitVec 64} {s out : Arm64.State}
    {message : Crypto.Reference.ByteList} {trace : List InstructionObservation}
    (binding : text sha = Crypto.ARM64.Imported.program base) (call : ShaCallResult base s out message trace) :
    LinkedExecution (text) s trace out := by
  obtain ⟨extent, entry⟩ := call.caller
  have inputs := caller_entry_inputs _ s message extent entry
  have observed := fetch_observed_raw_execution _ _ _ _ call.trace
  exact sha_words_in_linked_image base binding _ s out trace call.trace call.running
    (by simpa only [binding] using entry.loaded) (whole_call_permitted _)
    (whole_call_staticPath _ s message.bytes inputs out observed call.running)

#print axioms scalar_linked

end Crypto.BlsXmd.ARM64
