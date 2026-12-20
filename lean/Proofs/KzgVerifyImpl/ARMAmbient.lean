import Proofs.KzgVerifyImpl.ARMSerial
import Proofs.KzgG1Fft.ARMMulService

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}


open Crypto.ARM64.Linked (replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)
open Crypto.Kzg.G1Fft.ARM64.Session.Multiply (arm_path)

inductive UnitImage where
  | origin (i : Image)
  | negate
  | canon (i : Crypto.Kzg.FrCanonical.ARM64.Image)
  | mulP (i : Crypto.BlsG1Mul.ARM64.Standard.Image)
  | addP (i : Crypto.BlsG1Add.Standard.ARM64.Image)
  | flip
  | mulQ (i : Crypto.BlsG2Mul.ARM64.Image)
  | addQ (i : Crypto.BlsG2Add.ARM64.Image)
  | pairing (i : Crypto.BlsPairingCheck.ARM64.Piece)

def pairBase (base : Address) := base + BitVec.ofInt 64 CallSite.pairing.delta

def image (base : Address) : UnitImage → Arm64.Program
  | .origin i => imageAt base i
  | .negate => Crypto.KzgFrNeg.ARM64.image (negBase base)
  | .canon i => Crypto.Kzg.FrCanonical.ARM64.imageAt (canonBase base) i
  | .mulP i => i.program (mulPBase base)
  | .addP i => i.program (addPBase base)
  | .flip => Crypto.BlsFp2NegStandard.ARM64.program (flipBase base)
  | .mulQ i => i.program (mulQBase base)
  | .addQ i => i.program (addQBase base)
  | .pairing i => Crypto.BlsPairingCheck.ARM64.programAt (pairBase base) i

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
  | neg _ r =>
    exact replay_linked (imageAt := image base) (routine := UnitImage.negate) (ops := Crypto.KzgFrNeg.ARM64.program) r
      (checkStraightLine_permitted Crypto.KzgFrNeg.ARM64.image_decodes)
  | canon cpu r =>
    obtain ⟨_,_,_,p,rfl,rfl⟩ := r
    subst_vars
    exact place .canon (fun _ => rfl) p.linked
  | mulP r => exact place .mulP (fun _ => rfl) (arm_path r)
  | addP r => exact place .addP (fun _ => rfl) r
  | flip _ r =>
    exact replay_linked (imageAt := image base) (routine := UnitImage.flip) (ops := Crypto.BlsFp2NegStandard.ARM64.code) r
      (checkStraightLine_permitted Crypto.BlsG2Neg.ARM64.fp2_decodes)
  | mulQ _ r => exact place .mulQ (fun _ => rfl) r
  | addQ _ r => exact place .addQ (fun _ => rfl) r
  | pairing pos r _ =>
    rw [pos] at r
    exact place .pairing (fun _ => rfl) r
  | append _ _ x y => exact x.append y

#print axioms place
#print axioms Journey.linked

end Crypto.Kzg.VerifyImpl.ARM64.Stages
