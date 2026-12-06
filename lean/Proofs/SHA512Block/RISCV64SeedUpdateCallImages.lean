import Proofs.SHA512Block.RISCV64SeedFinalizeFrame
import Proofs.SHA512Block.RISCV64SeedUpdateResult

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512SeedImage.RISCV64 (update)

def seedUpdateSaveImage := update.take 14
def seedUpdateStatusImage := (update.drop 60).take 1
def seedUpdateReturnImage := update.drop 61

def seedUpdateEntered (s : CPU) := execute (callerEnter 0) s
def seedUpdateBody (s : CPU) := seedUpdateExit (seedUpdateEntered s)
def seedUpdateReturning (s : CPU) := execute seedFinalizeStatus (seedUpdateBody s)
def seedUpdateReturned (s : CPU) := execute (callerLeave 0) (seedUpdateReturning s)

end Crypto.SHA512Block.RISCV64
