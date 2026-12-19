import Proofs.BlsPairingCheck.ARMCode
import Proofs.BlsG1Affine.ARMLinked
import Proofs.BlsG2Affine.ARMLinked
import Proofs.BlsMillerLoop.ARMLinked
import Proofs.BlsFp12Conjugate.ARMLinked
import Proofs.BlsFp12MulStandard.ARMLinked
import Proofs.BlsFinalExponentiation.ARMLinked

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsPairingCheck.Image

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

def g1Base (base : Word) := base + BitVec.ofInt 64 arm64G1AffineDelta
def g2Base (base : Word) := base + BitVec.ofInt 64 arm64G2AffineDelta
def millerBase (base : Word) := base + BitVec.ofInt 64 arm64MillerDelta
def conjBase (base : Word) := base + BitVec.ofInt 64 arm64ConjugateDelta
def mulBase (base : Word) := base + BitVec.ofInt 64 arm64MultiplyDelta
def finalBase (base : Word) := base + BitVec.ofInt 64 arm64FinalDelta
def oneBase (base : Word) := base + BitVec.ofInt 64 arm64OneDelta

inductive Piece where
  | wrapper
  | g1 (image : BlsG1Affine.ARM64.Image)
  | g2 (image : BlsG2Affine.ARM64.Image)
  | miller (image : BlsMillerLoop.ARM64.Piece)
  | conj (image : BlsFp12Conjugate.ARM64.Image)
  | mul (image : BlsFp12MulStandard.ARM64.Image)
  | final (image : BlsFinalExponentiation.ARM64.Image)

def programAt (base : Word) : Piece → Arm64.Program
  | .wrapper => program base
  | .g1 i => BlsG1Affine.ARM64.imageAt (g1Base base) i
  | .g2 i => BlsG2Affine.ARM64.imageAt (g2Base base) i
  | .miller i => BlsMillerLoop.ARM64.programAt (millerBase base) i
  | .conj i => BlsFp12Conjugate.ARM64.linkedImage (conjBase base) i
  | .mul i => BlsFp12MulStandard.ARM64.imageAt (mulBase base) i
  | .final i => BlsFinalExponentiation.ARM64.Image.program (finalBase base) i

abbrev Path (base : Word) := LinkedExecution (programAt base)

variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation}

attribute [local irreducible] Arm64.Program.fetch Arm64.Program.fetchMem

theorem lift_path {ι : Type} {child : ι → Arm64.Program} (embed : ι → Piece)
    (address : ∀ i, child i = programAt base (embed i))
    (path : LinkedExecution child s es t) : Path base s es t := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out op image events allowed running site fetched _ ih =>
    rw [address] at site fetched
    exact .step (routine := embed image) allowed running site fetched ih

theorem lift_g1
    (path : LinkedExecution (BlsG1Affine.ARM64.imageAt (g1Base base)) s es t) :
    Path base s es t :=
  lift_path .g1 (fun _ => rfl) path

theorem lift_g2
    (path : LinkedExecution (BlsG2Affine.ARM64.imageAt (g2Base base)) s es t) :
    Path base s es t :=
  lift_path .g2 (fun _ => rfl) path

theorem lift_miller
    (path : LinkedExecution (BlsMillerLoop.ARM64.programAt (millerBase base)) s es t) :
    Path base s es t :=
  lift_path .miller (fun _ => rfl) path

theorem lift_conj
    (path : LinkedExecution (BlsFp12Conjugate.ARM64.linkedImage (conjBase base)) s es t) :
    Path base s es t :=
  lift_path .conj (fun _ => rfl) path

theorem lift_mul
    (path : LinkedExecution (BlsFp12MulStandard.ARM64.imageAt (mulBase base)) s es t) :
    Path base s es t :=
  lift_path .mul (fun _ => rfl) path

theorem lift_final
    (path : LinkedExecution (BlsFinalExponentiation.ARM64.Image.program (finalBase base)) s es t) :
    Path base s es t :=
  lift_path .final (fun _ => rfl) path

#print axioms lift_path
#print axioms lift_g1
#print axioms lift_g2
#print axioms lift_miller
#print axioms lift_conj
#print axioms lift_mul
#print axioms lift_final

end Crypto.BlsPairingCheck.ARM64
