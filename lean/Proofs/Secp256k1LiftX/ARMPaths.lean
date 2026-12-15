import Proofs.Secp256k1LiftX.ARMEntry
import Proofs.Secp256k1LiftX.ARMLinked
import Proofs.P256PointLoad.ARMStage
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.P256.PointLoad.ARM64 (checkCore storeCoordinate)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def checkX : List Instr := checkCore 1 ++ [xReject]
def prologue := enter ++ setup ++ testTag

theorem prologue_checked : checkStraightLine wrapperImage 0 prologue = true := by decide +kernel
theorem epilogue_checked : checkStraightLine wrapperImage 444 leave = true := by decide +kernel
theorem coordinate_checked : checkStraightLine wrapperImage 64 checkX = true := by decide +kernel
theorem store_checked : checkStraightLine wrapperImage 120 (storeCoordinate 0) = true := by decide +kernel

theorem check_tag (s : State) :
    (runDecoded checkX s).readReg64 .x21 = s.readReg64 .x21 :=
  (decoded_register_frame (fun n => decide (n = 21)) checkX s (by decide +kernel)).regs 21#5 rfl

theorem store_tag (s : State) :
    (runDecoded (storeCoordinate 0) s).readReg64 .x21 = s.readReg64 .x21 :=
  (decoded_register_frame (fun n => decide (n = 21)) (storeCoordinate 0) s (by decide +kernel)).regs 21#5 rfl

end Crypto.Secp256k1.LiftX.ARM64
