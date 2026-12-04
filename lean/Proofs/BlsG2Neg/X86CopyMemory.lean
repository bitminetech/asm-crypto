import Proofs.BlsG1Neg.X86CopyMemory
import Proofs.BlsG2Neg.CopyMemory

namespace Crypto.BlsG2Neg.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copiedMemory copy_byte_view)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem copied_words_memory (n : Nat) (m : Mem) (src dst : Val)
    (srcValid : (copyRegion src n).Valid) (dstValid : (copyRegion dst n).Valid)
    (sameOrDisjoint : src = dst ∨ (copyRegion src n).Disjoint (copyRegion dst n)) :
    byteView (copiedMemory n m src dst) = writeWords (byteView m) dst
      (fun i => (byteView m).read64 (src + BitVec.ofNat 64 (8 * i))) n := by
  rw [copy_byte_view]
  exact copied_words_memory_of_alias n _ src dst srcValid dstValid sameOrDisjoint

end Crypto.BlsG2Neg.X86_64
