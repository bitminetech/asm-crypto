import Proofs.Secp256k1LiftX.RISCVEntry
import Proofs.Secp256k1LiftX.RISCVLinked
import Proofs.P256PointLoad.RISCVCoordinatePath
import Proofs.P256PointLoad.OtherCoordinateStores

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute checkFragment)
open Crypto.P256.PointLoad.RISCV64 (readCoordinates compareModulus errorStatus reject
  storeCoordinate CheckedCoordinate aes_coordinates check_coordinate_effect)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

def frameImage := LiftXImage.RISCV64.instructions
def checkX : List Op := readCoordinates 1 ++ (compareModulus ++ [errorStatus, reject 260#64])
def prologue := enter ++ setup ++ testTag

theorem prologue_checked : checkFragment frameImage 0 prologue = true := by decide +kernel
theorem epilogue_checked : checkFragment frameImage 682 leave = true := by decide +kernel
theorem coordinate_checked : checkFragment frameImage 56 checkX = true := by decide +kernel
theorem store_checked : checkFragment frameImage 426 (storeCoordinate 0) = true := by decide +kernel

theorem coordinate_effect (s : CPU) : CheckedCoordinate 1 260#64 s (execute checkX s) := by
  have lowered := Crypto.AES128CTR.RISCV64.run_core (readCoordinates 1) s
  rw [aes_coordinates] at lowered
  rw [checkX,execute_append,← lowered]
  exact check_coordinate_effect _ _ s

end Crypto.Secp256k1.LiftX.RISCV64
