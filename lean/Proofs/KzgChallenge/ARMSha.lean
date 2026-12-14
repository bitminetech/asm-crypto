import Proofs.KzgChallenge.ARMCode
import Proofs.KzgChallenge.ARMAcceleratedEntry
import Proofs.HMACSHA256.ARM64ShaEntry
import Proofs.HMACSHA256.ARM64NativeExecution
import Proofs.KzgFrFromDigest.ARMPath

namespace Crypto.Kzg.Challenge.ARM64

set_option autoImplicit false
set_option maxRecDepth 8192

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ShaCallResult)

inductive Routine where
  | wrapper | hash | digest | multiply

def address (image : Image) (base : BitVec 64) : Routine → BitVec 64
  | .wrapper => base
  | .hash => base + BitVec.ofInt 64 image.linked.shaOffset
  | .digest => base + BitVec.ofInt 64 image.linked.digestOffset
  | .multiply => Crypto.Kzg.FrFromDigest.ARM64.multiplyBase
      (base + BitVec.ofInt 64 image.linked.digestOffset)

def Qualified.Profile.fast : Qualified.Profile → Bool
  | .linuxSha | .windowsSha | .macosSha | .linuxShaProbe | .windowsShaProbe => true
  | _ => false

def hashRegion (image : Image) (base : BitVec 64) : Crypto.Baseline.Region :=
  ⟨address image base .hash, if image.fast then 960 else 896⟩

def text (image : Image) (base : BitVec 64) : Routine → Arm64.Program
  | .wrapper => codeAt image.linked base
  | .hash => if image.fast then Crypto.ARM64.SHA.program (address image base .hash)
      else program (address image base .hash)
  | .digest => Crypto.Kzg.FrFromDigest.ARM64.codeImage (address image base .digest)
  | .multiply => Crypto.Kzg.FrMul.ARM64.program (address image base .multiply)

set_option maxHeartbeats 4000000 in
private theorem sha_words_in_linked_image
    (image : Image) (base : BitVec 64) (slow : image.fast = false) (words : List (BitVec 32)) (s out : Arm64.State)
    (trace : List InstructionObservation)
    (observed : runWordsObserved words s = some (out, trace)) (running : out.status = .Running)
    (loaded : (text image base .hash).CodeLoaded s.mem)
    (permitted : PermittedWords words)
    (path : StaticPath (address image base .hash) words s) :
    LinkedExecution (text image base) s trace out := by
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
        have site : (text image base .hash).fetch s.pc = some op := by
          simpa only [text, slow, Bool.false_eq_true, if_false] using path.1
        have actualFetch := loaded_fetch_of_fetch loaded site
        have nextLoaded : (text image base .hash).CodeLoaded next.mem :=
          permitted_codeLoaded op admitted s loaded
        have restRun := ih next events tail nextLoaded permitted.tail path.2
        exact LinkedExecution.step (imageAt := text image base) (routine := Routine.hash)
          step (permitted_running_before op admitted s nextRunning) site actualFetch restRun

theorem sha_in_linked_image {image : Image} {base : BitVec 64} {s out : Arm64.State}
    {message : Crypto.Reference.ByteList} {trace : List InstructionObservation}
    (slow : image.fast = false) (call : ShaCallResult (address image base .hash) s out message trace) :
    LinkedExecution (text image base) s trace out := by
  obtain ⟨extent, entry⟩ := call.caller
  have inputs := caller_entry_inputs _ s message extent entry
  have observed := fetch_observed_raw_execution _ _ _ _ call.trace
  exact sha_words_in_linked_image image base slow _ s out trace call.trace call.running
    (by simpa only [text, slow, Bool.false_eq_true, if_false] using entry.loaded) (whole_call_permitted _)
    (whole_call_staticPath _ s message.bytes inputs out observed call.running)

theorem digest_in_linked_image (image : Image) (base : BitVec 64) {s out : Arm64.State}
    {trace : List InstructionObservation} (run : LinkedExecution
      (Crypto.Kzg.FrFromDigest.ARM64.imageAt (address image base .digest)) s trace out) :
    LinkedExecution (text image base) s trace out := by
  induction run with
  | nil state live => exact .nil state live
  | @step s out op routine events allowed live fetch loaded tail ih =>
    cases routine
    · exact LinkedExecution.step (imageAt := text image base) (routine := Routine.digest)
        allowed live fetch loaded ih
    · exact LinkedExecution.step (imageAt := text image base) (routine := Routine.multiply)
        allowed live fetch loaded ih

end Crypto.Kzg.Challenge.ARM64
