import Proofs.P256PointAffine.RISCVLinked
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.P256.PointAffine.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (Op callerEnter callerLeave scalar)
open Crypto.P256.ModPow.RISCV64 (liftProduct)
open Crypto.P256.PointLoad.RISCV64 (moveArgument addressArgument)
open PointAffineImage.RISCV64 (callSites)

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

def savePointers : List Op :=
  [moveArgument 9 10, moveArgument 18 11,
    scalar (.auipc 27 0) 4, scalar (.addi 27 27 0x788#64) 4]

def initializeOne : List Op :=
  [scalar (.addi 5 0 1) 2, scalar (.store .double 5 2 32) 2,
    scalar (.store .double 0 2 40) 2, scalar (.store .double 0 2 48) 2,
    scalar (.store .double 0 2 56) 2]

def powerArguments : List Op :=
  [moveArgument 10 2, addressArgument 11 18 64 4, scalar (.auipc 12 4096) 4,
    scalar (.addi 12 12 (BitVec.ofInt 64 (-0x760))) 4, moveArgument 13 27]

def powerJump : Op := .core (.core (.jal 1 94))

def callOffset (i : ProductIndex) : Nat := callSites[i.val + 1]!

def argumentOffset (i : ProductIndex) : Nat :=
  callOffset i - (((arguments (product i)).map Op.width).sum)

def jump (i : ProductIndex) : Op :=
  .core (.core (.jal 1 (BitVec.ofNat 64 (multiplyOffset - callOffset i))))

private def frameCheck (base : Addr) : Prop :=
    checkFragment (imagesAt base) .wrapper 0 ((callerEnter 64 ++ savePointers).map liftProduct) = true ∧
    checkFragment (imagesAt base) .wrapper 40 (initializeOne.map liftProduct) = true ∧
    checkFragment (imagesAt base) .wrapper 50 (powerArguments.map liftProduct) = true ∧
    (imagesAt base).decode .wrapper 66 = some (liftProduct powerJump) ∧
    checkFragment (imagesAt base) .wrapper 126 ((callerLeave 64).map liftProduct) = true

theorem frame_checked {base : Addr} : frameCheck base :=
  (by unfold frameCheck; decide +kernel : frameCheck 0#64)

private def productCheck (base : Addr) (i : ProductIndex) : Prop :=
    checkFragment (imagesAt base) .wrapper (argumentOffset i) ((arguments (product i)).map liftProduct) = true ∧
    (imagesAt base).decode .wrapper (callOffset i) = some (liftProduct (jump i))

theorem product_checked {base : Addr} (i : ProductIndex) : productCheck base i :=
  (by unfold productCheck; decide +kernel : ∀ j : ProductIndex, productCheck 0#64 j) i

end Crypto.P256.PointAffine.RISCV64
