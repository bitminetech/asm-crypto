import Proofs.BlsFinalExponentiation.Stages
import Proofs.BlsFinalExponentiation.X86Code
import Proofs.X86_64.FieldReplay
import Proofs.ModularAdd.X86Replay

namespace Crypto.BlsFinalExponentiation.X86_64

open X86
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.P256.ModAdd.X86_64 (operationChecked)
open Crypto.HMACSHA256.X86_64 (returnCode)


def checkFragment (bytes : List (Array UInt8)) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt decodeChunk bytes off = some i ∧ off + i.len ≤ Crypto.Keccak256.byteLength bytes ∧ off < 2 ^ 64) &&
      operationChecked i.op && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment bytes (off + i.len) tail

def argumentBytes (site : Site) : Nat := ((arguments site).map Instr.len).sum

def stages : List Stage :=
  (plan.zip x86CallSites).map (fun (site, off) => ⟨site, off - argumentBytes site, off, off + 5⟩)

def checkStages (adx : Bool) (start : Nat) : List Stage → Bool
  | [] => start == 463
  | step :: tail =>
    (start == step.start) && (start + argumentBytes step.site == step.call) &&
      (step.next == step.call + 5) &&
      checkFragment (instructions adx) start (arguments step.site) &&
      decide (decodeAt decodeChunk (instructions adx) step.call = some (call adx step.site step.call)) &&
      checkStages adx step.next tail

set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

theorem plan_sites : stages.map Stage.site = plan := by decide +kernel

theorem fragments (adx : Bool) :
    checkFragment (instructions adx) 0 (capture.take 10) = true ∧
    checkFragment (instructions adx) 25 ((capture.drop 10).take 2) = true ∧
    checkFragment (instructions adx) 35 (capture.drop 12) = true ∧
    checkStages adx 52 stages = true ∧
    checkFragment (instructions adx) 463 (returnCode 8#64 4) = true := by
  cases adx <;> decide +kernel

end Crypto.BlsFinalExponentiation.X86_64
