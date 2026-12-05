import Proofs.ARM64.LinkedExecution
import Proofs.ARM64.ImportedFetchTrace

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State Program Instr Memory)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution Word)

private theorem fetch_decodes {program : Program} {m : Memory} {pc : Word} {op : Instr}
    (fetched : program.fetchMem m pc = some op) : Arm64.decode (m.read32 pc) = some op := by
  unfold Program.fetchMem at fetched
  split at fetched
  · contradiction
  · split at fetched
    · contradiction
    · split at fetched
      · contradiction
      · exact fetched

theorem get_same_length {Image : Type} {image : Image → Program} {s a b : State}
    {one two : List InstructionObservation}
    (left : LinkedExecution image s one a) (right : LinkedExecution image s two b)
    (length : one.length = two.length) : a = b ∧ one = two := by
  induction left generalizing two b with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, rfl⟩
    | step => simp at length
  | @step first last op saved events allowed live addressed fetched trail ih =>
    cases right with
    | nil => simp at length
    | @step _ _ next other rest allowedB liveB addressedB fetchedB trailB =>
      have ops : op = next := Option.some.inj ((fetch_decodes fetched).symm.trans (fetch_decodes fetchedB))
      subst next
      have tailLength : events.length = rest.length := by simpa using length
      obtain ⟨state, observations⟩ := ih trailB tailLength
      exact ⟨state, congrArg (List.cons _) observations⟩

end Crypto.Kzg.RootsOfUnity.ARM64
