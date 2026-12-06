import Proofs.KzgChallenge.RISCVFragments
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame runOps runRange)

def runWrapper (s : CPU) (ops : List Op) : CPU := ops.foldl (fun t i => i.step t) s

theorem lifted_run (ops : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    runWrapper s (ops.map fun i => Op.core (.core i)) = runOps ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    change runWrapper (op.step s) (ops.map fun i => Op.core (.core i)) = runOps ops (op.step s)
    exact ih _

theorem frame_decode (image : Image) :
    ((image.chunks.take 14).mapM decodeChunk) = some ((enterCode .key).map fun i => Op.core (.core i)) := by
  cases image <;> decide +kernel

theorem exit_decode (image : Image) :
    decodeFragment image .exit = some ((returnCode .key).map fun i => Op.core (.core i)) := by
  cases image <;> decide +kernel

theorem frame_run (image : Image) (s : CPU) :
    ((image.chunks.take 14).mapM decodeChunk).map (runWrapper s) = some (enteredFrame .key s) := by
  rw [frame_decode]
  simp only [Option.map_some, lifted_run]
  have effect := Crypto.HMACSHA256.RISCV64.enter_frame .key s
  simpa only [runRange, Crypto.HMACSHA256.RISCV64.entered_decoded, Option.map_some] using effect

theorem exit_run (image : Image) (s : CPU) :
    (decodeFragment image .exit).map (runWrapper s) = some (restoredFrame .key s) := by
  rw [exit_decode]
  simp only [Option.map_some, lifted_run]
  have effect := Crypto.HMACSHA256.RISCV64.return_frame .key s
  simpa only [runRange, Crypto.HMACSHA256.RISCV64.returned_decoded, Option.map_some] using effect

end Crypto.Kzg.Challenge.RISCV64
