import Proofs.KzgVerifyImpl.ARMAmbient
import Proofs.KzgVerifyKzgProof.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


inductive UnitImage where
  | origin (i : Image)
  | point (c : Phase) (which : c.point) (i : KzgValidateG1.ARM64.ImageKind)
  | scalar (c : Phase) (which : c.scalar) (i : Crypto.Kzg.FrFromBytes.ARM64.Image)
  | worker (i : Crypto.Kzg.VerifyImpl.ARM64.Stages.UnitImage)

def image (base : Address) : UnitImage → Arm64.Program
  | .origin i => imageAt base i
  | .point c _ i => KzgValidateG1.ARM64.imageAt (base + BitVec.ofInt 64 (delta c)) i
  | .scalar c _ i => Crypto.Kzg.FrFromBytes.ARM64.imageAt (base + BitVec.ofInt 64 (delta c)) i
  | .worker i => Crypto.Kzg.VerifyImpl.ARM64.Stages.image (base + BitVec.ofInt 64 (delta .verify)) i

variable {e : List InstructionObservation}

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

theorem Journey.linked (h : Journey base s e t) : LinkedExecution (image base) s e t := by
  induction h with
  | wrapper r => exact place .origin (fun _ => rfl) r
  | point c q r => exact place (.point c q) (fun _ => rfl) r
  | scalar c q _ r => exact place (.scalar c q) (fun _ => rfl) r.path
  | worker r => exact place .worker (fun _ => rfl) r.linked
  | append _ _ i j => exact i.append j

#print axioms place
#print axioms Journey.linked

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
