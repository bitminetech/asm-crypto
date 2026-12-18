import Proofs.BlsHashToG2Point.ARMResume
import Proofs.BlsHashToG2Point.Access
import Proofs.KzgChallenge.ARMMemory

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)

variable {l : Layout} {base : BitVec 64} {s t : Arm64.State} {e : List InstructionObservation}

theorem linked_retained {ι : Type} {image : ι → Arm64.Program}
    (run : LinkedExecution image s e t) : Retained s.mem t.mem :=
  ⟨funext run.keeps_permissions,linked_readable run⟩

theorem Route.retained (path : Route l base s e t) : Retained s.mem t.mem := by
  cases path with
  | convert _ r => exact linked_retained r.path
  | map _ r => exact linked_retained r.path
  | iso _ r => exact linked_retained r.path
  | add _ r => exact linked_retained r.path

#print axioms linked_retained
#print axioms Route.retained

end Crypto.BlsHashToG2Point.ARM64.Stages
