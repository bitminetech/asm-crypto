import Proofs.BlsFpPow.ARMStandardResources
import Proofs.Poly1305.ARM64LinkedPermissions

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (local_keeps_read)

theorem linked_keeps_read {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) (address : Word) (width : Nat)
    (readable : s.mem.canRead address width = true) : t.mem.canRead address width = true := by
  induction run with
  | nil => exact readable
  | @step before after instruction routine actions allow live fetched fromMem rest ih =>
    apply ih
    cases allow with
    | localStep admissible => exact local_keeps_read instruction admissible _ _ _ readable
    | call => exact readable
    | pure effects => rwa [effects.keepsMemory]

theorem linked_keeps_write {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) (address : Word) (width : Nat) :
    t.mem.canWrite address width = s.mem.canWrite address width := by
  unfold Memory.canWrite
  induction width generalizing address with
  | zero => rfl
  | succ width ih =>
    simp only [Memory.allPerm, run.keeps_permissions, ih]

end Crypto.BlsFpPow.ARM64.Standard
