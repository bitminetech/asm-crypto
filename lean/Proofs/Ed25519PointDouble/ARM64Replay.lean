import Proofs.Ed25519PointDouble.ARM64FieldCalls
import Proofs.Ed25519PointEncode.ARM64NativeFrame
import Proofs.Poly1305.ARM64LinkedPermissions

namespace Crypto.Ed25519.PointDouble.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution local_keeps_read)
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.Ed25519.PointEncode.ARM64 (operation_frame)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)

theorem stationaryReplay {image : Program} {s out serial : State} {code : List Instr}
    {events : List InstructionObservation} {scope : BorrowScope} {tick : Nat}
    (one : Replay image s code events serial)
    {actual : List InstructionObservation}
    (two : ScheduledExecution image (stationary scope) tick s actual out) (same : events = actual) : out = serial := by
  induction one generalizing tick actual with
  | nil =>
    cases two
    · rfl
    · cases same
  | @step before middle op code events live site fetched later ih =>
    cases two with
    | nil => cases same
    | @step _ _ _ _ _ _ _ source _ _ tail =>
      have agree := Option.some.inj (fetched.symm.trans source)
      cases agree
      exact ih tail (List.cons.inj same).2

theorem keepsRead {Images : Type} {images : Images → Program} {s out : State}
    {events : List InstructionObservation} (run : LinkedExecution images s events out)
    (p : Word) (n : Nat) (read : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
  induction run with
  | nil => exact read
  | @step before out op routine obs actual _ _ _ _ ih =>
    apply ih
    cases actual with
    | localStep allowed => exact local_keeps_read op allowed before p n read
    | call _ => exact read
    | pure keep => simpa only [keep.keepsMemory] using read

theorem keepsCell {Images : Type} {images : Images → Program} {s out : State}
    {events : List InstructionObservation} (run : LinkedExecution images s events out)
    {scope : BorrowScope} (owned : ∀ e ∈ events, CallAccess scope (observedAccessEvent e))
    (p : Word) (apart : ¬scope.exclusive p) : out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step before out op routine obs actual _ _ _ _ ih =>
    have first := owned _ List.mem_cons_self
    have tail := ih (fun e here => owned e (List.mem_cons_of_mem _ here))
    refine tail.trans ?_
    cases actual with
    | localStep checked =>
      refine operation_frame scope op before (.localStep checked) ?_ p apart
      intro a present write j fit
      exact first.2.1 _ ⟨a, present, write, j, fit, rfl⟩
    | call _ => rfl
    | pure keep => rw [keep.keepsMemory]

theorem mapRun {Images Other : Type} {before : Images → Program} {after : Other → Program}
    (select : Images → Other) (same : ∀ i, after (select i) = before i)
    {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution before s events t) : LinkedExecution after s events t := by
  induction run with
  | nil _ live => exact .nil _ live
  | @step u v op kind rest allowed live site fetch _ ih =>
    exact .step (routine := select kind) allowed live (by rw [same]; exact site)
      (by rw [same]; exact fetch) ih

end Crypto.Ed25519.PointDouble.ARM64
