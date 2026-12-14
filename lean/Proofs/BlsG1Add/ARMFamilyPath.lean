import Proofs.ARM64.LinkedExecution
import Proofs.BlsG1Add.ARMLinked

set_option autoImplicit false

namespace Crypto.BlsG1Add.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)

abbrev FamilyPath (base : Word) :=
  Crypto.ARM64.Linked.LinkedExecution (fun i : Image => i.program base)

theorem to_family_path {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) : FamilyPath base s events t := by
  induction path with
  | nil s live => exact .nil _ live
  | @step _ _ op routine _ allowed running site fetched _ ih =>
    have grant : Crypto.ARM64.Linked.Operation op := by
      cases allowed with
      | localStep ok => exact .localStep ok
      | call d => exact .call d
    exact .step (routine := routine) grant running site fetched ih

end Crypto.BlsG1Add.ARM64
