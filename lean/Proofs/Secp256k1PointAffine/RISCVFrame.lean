import Proofs.Secp256k1PointAffine.RISCVLinked
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (Op scalar)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)
open Crypto.P256.PointLoad.RISCV64 (moveArgument addressArgument)
open PointAffineImage.RISCV64 (callSites)

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

def saved : List (Crypto.RISCV64.Reg × Addr) :=
  [(1, 96), (8, 104), (9, 112), (18, 120), (19, 128), (20, 136), (21, 144)]

def enter : List Op :=
  scalar (.addi 2 2 (-160#64)) 2 :: saved.map (fun (reg, off) => scalar (.store .double reg 2 off) 2)

def leave : List Op :=
  saved.map (fun (reg, off) => scalar (.load .double reg 2 off) 2) ++
    [scalar (.addi 2 2 160) 2, scalar .ret 2]

def savePointers : List Op :=
  [moveArgument 9 11, moveArgument 18 10,
    scalar (.auipc 21 0) 4, scalar (.addi 21 21 0x794#64) 4]

def initializeOne : List Op :=
  [scalar (.addi 5 0 1) 2, scalar (.store .double 5 2 32) 2,
    scalar (.store .double 0 2 40) 2, scalar (.store .double 0 2 48) 2,
    scalar (.store .double 0 2 56) 2]

def powerArguments : List Op :=
  [addressArgument 10 18 64 4, scalar (.auipc 11 4096) 4,
    scalar (.addi 11 11 (BitVec.ofInt 64 (-0x732))) 4, moveArgument 12 21, moveArgument 13 2]

def powerJump : Op := .core (.core (.jal 1 74))

def callOffset (i : ProductIndex) : Nat := callSites[i.val + 1]!

def argumentOffset (i : ProductIndex) : Nat :=
  callOffset i - (((arguments (product i)).map Op.width).sum)

def jump (i : ProductIndex) : Op :=
  .core (.core (.jal 1 (BitVec.ofNat 64 (multiplyOffset - callOffset i))))

private def frameCheck (base : Addr) : Prop :=
    checkFragment (imagesAt base) .wrapper 0 ((enter ++ savePointers).map liftProduct) = true ∧
    checkFragment (imagesAt base) .wrapper 28 (initializeOne.map liftProduct) = true ∧
    checkFragment (imagesAt base) .wrapper 38 (powerArguments.map liftProduct) = true ∧
    (imagesAt base).decode .wrapper 54 = some (liftProduct powerJump) ∧
    checkFragment (imagesAt base) .wrapper 98 (leave.map liftProduct) = true

theorem frame_checked {base : Addr} : frameCheck base :=
  (by unfold frameCheck; decide +kernel : frameCheck 0#64)

private def productCheck (base : Addr) (i : ProductIndex) : Prop :=
    checkFragment (imagesAt base) .wrapper (argumentOffset i) ((arguments (product i)).map liftProduct) = true ∧
    (imagesAt base).decode .wrapper (callOffset i) = some (liftProduct (jump i))

theorem product_checked {base : Addr} (i : ProductIndex) : productCheck base i :=
  (by unfold productCheck; decide +kernel : ∀ j : ProductIndex, productCheck 0#64 j) i

end Crypto.Secp256k1.PointAffine.RISCV64
