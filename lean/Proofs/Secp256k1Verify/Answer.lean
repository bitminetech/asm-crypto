import Proofs.Secp256k1Sign.Pick
import Proofs.Secp256k1Verify.Check
import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.Secp256k1.Verify
open Arm64 (Memory)
open Sign (bit64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

def status : Option Bool → BitVec 64
  | none => 5
  | some _ => 0

def answer (m : Memory) (p : BitVec 64) : Option Bool → Memory
  | none => m
  | some b => m.write64 p (bit64 b)

theorem answer_read (m : Memory) (p : BitVec 64) (b : Bool) :
    (answer m p (some b)).read64 p = bit64 b := by
  have eq := writeWords_word m p (fun _ => bit64 b) 1 0 (by decide) (by decide)
  simpa [writeWords,answer] using eq

theorem answer_away (m : Memory) (p q : BitVec 64) (result : Option Bool)
    (away : 8 ≤ (q - p).toNat) : (answer m p result).cells q = m.cells q := by
  cases result with
  | none => rfl
  | some b => exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ away

end Crypto.Secp256k1.Verify
