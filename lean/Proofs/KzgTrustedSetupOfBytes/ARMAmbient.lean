import Proofs.KzgTrustedSetupOfBytes.ARMSerial
import Proofs.BlsHashToG2Point.ARMAmbient

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn observedAccessEvent BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsXmd.ARM64 (Context)

local notation "CPU" => Arm64.State
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule HardwareFPCRFrames modelStep modelEnvironment lift_schedule)
open Crypto.HMACSHA256.ARM64 (acceleratedKeySHAEnvironment)
open Crypto.BlsXmd.ARM64 (Schedule)


open Crypto.BlsHashToG2Point.ARM64.Stages (Allowed)

inductive UnitImage where
  | origin (i : Image)
  | first (c : Series) (i : BlsG1Uncompress.ARM64.Image)
  | second (i : BlsG2Uncompress.ARM64.Image)

def image (base : Address) : UnitImage → Arm64.Program
  | .origin i => imageAt base i
  | .first c i => BlsG1Uncompress.ARM64.imageAt (target c base) i
  | .second i => BlsG2Uncompress.ARM64.imageAt (target .second base) i

variable {base : Address} {s t : CPU} {e : List InstructionObservation} {sc : BorrowScope}

theorem place {α : Type} {localCode : α → Arm64.Program}
    (which : α → UnitImage) (eq : ∀ i, image base (which i) = localCode i)
    (run : LinkedExecution localCode s e t) : LinkedExecution (image base) s e t := by
  induction run with
  | nil a live => exact .nil a live
  | @step before out op im log allowed running pc fetch _ ih =>
    refine @LinkedExecution.step UnitImage (image base)
      before out op (which im) log allowed running ?_ ?_ ih
    · rw [eq];exact pc
    · rw [eq];exact fetch


theorem Journey.full (path : Journey base s e t) :
    LinkedExecution (image base) s e t := by
  induction path with
  | wrapper h => exact place .origin (fun _ => rfl) h
  | first c w h =>
    cases c
    · exact place (.first .lagrange) (fun _ => rfl) h.run
    · exact place (.first .monomial) (fun _ => rfl) h.run
    · contradiction
  | second c w h =>
    have eq : c = .second := by cases c <;> first | rfl | contradiction
    subst c
    exact place .second (fun _ => rfl) h.run
  | append _ _ a b => exact a.append b

theorem Journey.realize (path : Journey base s e t)
    (perm : ScopedPermissions sc s.mem) (env : BorrowEnvironment sc (fun _ => True)) (fp : BitVec 32) :
    ∃ out, FramedSchedule (image base) env modelStep (modelEnvironment env)
      0 ⟨s,fp⟩ e ⟨out,fp⟩ ∧ CPUProjection t = CPUProjection out ∧
      SameCellsOn sc.protected t.mem out.mem ∧ Allowed sc e := by
  have run := path.full
  have rights := run.borrowed_accesses perm
  obtain ⟨final,actual,regs,mem⟩ := run.scheduled_owned env rights 0 s rfl (fun _ _ => rfl)
  exact ⟨final,lift_schedule actual fp,regs,mem,rights⟩

#print axioms place
#print axioms Journey.full
#print axioms Journey.realize

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
