import Proofs.BlsG1Neg.X86CopyLoop
import Proofs.BlsG1Neg.CopyMemory
import Proofs.X86_64.Memory64

namespace Crypto.BlsG1Neg.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem copy_byte_view (n : Nat) (m : Mem) (src dst : Val) :
    byteView (copiedMemory n m src dst) = Crypto.BlsG1Neg.copiedMemory n (byteView m) src dst := by
  induction n generalizing m src dst with
  | zero => rfl
  | succ n ih =>
    rw [copiedMemory, Crypto.BlsG1Neg.copiedMemory, ih, byteView_write64, byteView_read64]

theorem copied_words_memory (n : Nat) (m : Mem) (src dst : Val)
    (srcValid : (copyRegion src n).Valid) (dstValid : (copyRegion dst n).Valid)
    (separate : (copyRegion src n).Disjoint (copyRegion dst n)) :
    byteView (copiedMemory n m src dst) =
      writeWords (byteView m) dst (fun i => (byteView m).read64 (src + BitVec.ofNat 64 (8 * i))) n := by
  rw [copy_byte_view]
  exact Crypto.BlsG1Neg.copied_words_memory n (byteView m) src dst srcValid dstValid separate

end Crypto.BlsG1Neg.X86_64
