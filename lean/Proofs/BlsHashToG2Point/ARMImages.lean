import Proofs.BlsHashToG2Point.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn observedAccessEvent BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsXmd.ARM64 (Context)

local notation "CPU" => Arm64.State

inductive UnitImage where
  | origin (im : Image)
  | worker (im : BlsXmd.ARM64.Part)
  | convert (site : CallSite) (im : BlsFpFromBytes64.ARM64.Image)
  | map (site : CallSite) (im : BlsSimpleSwu.ARM64.Image)
  | iso (site : CallSite) (im : BlsIsoMapG2.ARM64.Image)
  | add (site : CallSite) (im : BlsG2Add.ARM64.Image)
  | clear (site : CallSite) (im : BlsClearCofactor.ARM64.Image)

def childBase (base : Address) (site : CallSite) := base + BitVec.ofInt 64 site.delta

def image (base : Address) (c : Context) : UnitImage → Arm64.Program
  | .origin i => imageAt base i
  | .worker i => c.code i
  | .convert k i => BlsFpFromBytes64.ARM64.imageAt (childBase base k) i
  | .map k i => BlsSimpleSwu.ARM64.imageAt (childBase base k) i
  | .iso k i => BlsIsoMapG2.ARM64.imageAt (childBase base k) i
  | .add k i => i.program (childBase base k)
  | .clear k i => i.program (childBase base k)

variable {l : Layout} {base top : Address} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {s t u v a : CPU}
  {e f : List InstructionObservation} {sc : BorrowScope}

theorem place {α : Type} {localCode : α → Arm64.Program}
    (which : α → UnitImage) (eq : ∀ i, image base c (which i) = localCode i)
    (run : LinkedExecution localCode s e t) : LinkedExecution (image base c) s e t := by
  induction run with
  | nil a live => exact .nil a live
  | @step before out op im log allowed running pc fetch _ ih =>
    refine @LinkedExecution.step UnitImage (image base c)
      before out op (which im) log allowed running ?_ ?_ ih
    · rw [eq];exact pc
    · rw [eq];exact fetch

theorem Path.linked (c : Context) (h : Path l base top s e t) :
    LinkedExecution (image base c) s e t := by
  induction h with
  | wrapper _ run => exact place .origin (fun _ => rfl) run
  | append _ _ x y => exact x.append y
  | @child a i s log t active _ run =>
    cases run with
    | clear _ _ h => exact place (.clear (site i active)) (fun _ => rfl) h.path
    | early r =>
      cases r with
      | convert _ h => exact place (.convert (site i active)) (fun _ => rfl) h.path
      | map _ h => exact place (.map (site i active)) (fun _ => rfl) h.path
      | iso _ h => exact place (.iso (site i active)) (fun _ => rfl) h.path
      | add _ h => exact place (.add (site i active)) (fun _ => rfl) h.path

#print axioms place
#print axioms Path.linked

end Crypto.BlsHashToG2Point.ARM64.Stages
