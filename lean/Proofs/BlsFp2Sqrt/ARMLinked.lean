import Models.BlsFp2SqrtImage
import Proofs.BlsFpInverse.ARMStandardLinked
import Proofs.BlsFpAdd.ARMStandardEqual
import Proofs.BlsFpMul.ARMReplay

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (routineImage)

abbrev Address := BitVec 64

def atDelta (base : Address) (delta : Int) : Address :=
  base + BitVec.ofInt 64 delta

def powerAt (base : Address) := atDelta base arm64PowerDelta
def inverseAt (base : Address) := atDelta base arm64InverseDelta
def mulAt (base : Address) := atDelta base arm64MulDelta
def addAt (base : Address) := atDelta base arm64AddDelta

inductive Image where
  | wrapper | power | inverse | multiply | addition

abbrev nestedMulAt := mulAt

def imageAt (base : Address) : Image → Program
  | .wrapper => routineImage arm64Instructions base
  | .power => BlsFpPow.ARM64.Standard.wrapperImage (powerAt base)
  | .inverse => BlsFpInverse.ARM64.Standard.imageAt (inverseAt base) .inverse
  | .multiply => BlsFpMul.ARM64.StandardPublic.program (mulAt base)
  | .addition => BlsFpAdd.ARM64.Standard.program (addAt base)

theorem power_product (base : Address) :
    BlsFpPow.ARM64.Standard.productBase (powerAt base) = nestedMulAt base := by
  simp only [BlsFpPow.ARM64.Standard.productBase, powerAt, nestedMulAt, mulAt, atDelta, BitVec.add_assoc]
  rfl

theorem inverse_power (base : Address) :
    BlsFpInverse.ARM64.Standard.powAt (inverseAt base) = powerAt base := by
  simp only [BlsFpInverse.ARM64.Standard.powAt, inverseAt, powerAt, atDelta, BitVec.add_assoc]
  rfl

private def powerImage : BlsFpPow.ARM64.Standard.Image → Image
  | .wrapper => .power
  | .product => .multiply

private def inverseImage : BlsFpInverse.ARM64.Standard.Image → Image
  | .inverse => .inverse
  | .power => .power
  | .multiply => .multiply

theorem power_image (base : Address) (i : BlsFpPow.ARM64.Standard.Image) :
    imageAt base (powerImage i) = BlsFpPow.ARM64.Standard.imageAt (powerAt base) i := by
  cases i
  · rfl
  · change BlsFpMul.ARM64.StandardPublic.program (nestedMulAt base) = BlsFpMul.ARM64.StandardPublic.program (BlsFpPow.ARM64.Standard.productBase (powerAt base))
    rw [power_product]

theorem inverse_image (base : Address) (i : BlsFpInverse.ARM64.Standard.Image) :
    imageAt base (inverseImage i) = BlsFpInverse.ARM64.Standard.imageAt (inverseAt base) i := by
  cases i
  · rfl
  · change BlsFpPow.ARM64.Standard.wrapperImage (powerAt base) =
      BlsFpPow.ARM64.Standard.wrapperImage (BlsFpInverse.ARM64.Standard.powAt (inverseAt base))
    rw [inverse_power]
  · change BlsFpMul.ARM64.StandardPublic.program (nestedMulAt base) =
      BlsFpMul.ARM64.StandardPublic.program (BlsFpPow.ARM64.Standard.productBase (BlsFpInverse.ARM64.Standard.powAt (inverseAt base)))
    rw [inverse_power, power_product]

theorem embed_power {base : Address} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution (BlsFpPow.ARM64.Standard.imageAt (powerAt base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction path with
  | nil s live => exact .nil s live
  | @step s out op routine trace permits live site loaded _ ih =>
    exact .step (routine := powerImage routine) permits live
      (by rw [power_image]; exact site) (by rw [power_image]; exact loaded) ih

theorem embed_inverse {base : Address} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution (BlsFpInverse.ARM64.Standard.imageAt (inverseAt base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction path with
  | nil s live => exact .nil s live
  | @step s out op routine trace permits live site loaded _ ih =>
    exact .step (routine := inverseImage routine) permits live
      (by rw [inverse_image]; exact site) (by rw [inverse_image]; exact loaded) ih

end Crypto.BlsFp2Sqrt.ARM64
