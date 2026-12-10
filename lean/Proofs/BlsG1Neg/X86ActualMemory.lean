import Proofs.BlsG1Neg.X86ActualCallee
import Proofs.BlsG1Neg.X86CopyMemory
import Proofs.BlsG1Neg.WordOutput

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copiedMemory copied_words_memory)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

theorem copied_word (m : Mem) (src dst : Val) (i : Nat) (index : i < 6)
    (srcValid : (copyRegion src 6).Valid) (dstValid : (copyRegion dst 6).Valid)
    (separate : (copyRegion src 6).Disjoint (copyRegion dst 6)) :
    (Crypto.BlsG1Neg.X86_64.copiedMemory 6 m src dst).readSize .q (dst + BitVec.ofNat 64 (8 * i)) =
      m.readSize .q (src + BitVec.ofNat 64 (8 * i)) := by
  rw [byteView_read64, Crypto.BlsG1Neg.X86_64.copied_words_memory 6 m src dst srcValid dstValid separate,
    writeWords_word _ _ _ 6 i index (by decide), ← byteView_read64]

theorem copied_words (s : Cpu) (src dst : Val)
    (srcValid : (copyRegion src 6).Valid) (dstValid : (copyRegion dst 6).Valid)
    (separate : (copyRegion src 6).Disjoint (copyRegion dst 6)) :
    Crypto.BlsFpNeg.X86_64.Standard.memoryWords
      {s with mem := Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst} dst =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords s src := by
  have h (i : Fin 6) := copied_word s.mem src dst i.val i.isLt srcValid dstValid separate
  have zero := h 0
  change (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 0#64) =
    s.mem.readSize .q (src + 0#64) at zero
  rw [BitVec.add_zero, BitVec.add_zero] at zero
  unfold Crypto.BlsFpNeg.X86_64.Standard.memoryWords
  simp only
  rw [zero, show (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 8) = s.mem.readSize .q (src + 8) from h 1,
    show (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 16) = s.mem.readSize .q (src + 16) from h 2,
    show (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 24) = s.mem.readSize .q (src + 24) from h 3,
    show (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 32) = s.mem.readSize .q (src + 32) from h 4,
    show (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 40) = s.mem.readSize .q (src + 40) from h 5]

theorem copied_preserves_words (s : Cpu) (source src dst : Val)
    (sourceValid : (copyRegion source 6).Valid)
    (srcValid : (copyRegion src 6).Valid) (dstValid : (copyRegion dst 6).Valid)
    (separate : (copyRegion src 6).Disjoint (copyRegion dst 6))
    (sourceSeparate : (copyRegion source 6).Disjoint (copyRegion dst 6)) :
    Crypto.BlsFpNeg.X86_64.Standard.memoryWords
      {s with mem := Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst} source =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords s source := by
  have view := Crypto.BlsG1Neg.X86_64.copied_words_memory 6 s.mem src dst srcValid dstValid separate
  have same := Crypto.BlsG1Neg.separate_words (m := byteView s.mem) (src := source) (dst := dst)
    (fun i => (byteView s.mem).read64 (src + BitVec.ofNat 64 (8 * i))) sourceValid dstValid sourceSeparate
  rw [← view] at same
  simpa [Crypto.BlsFpNeg.X86_64.Standard.memoryWords, Crypto.BlsFpNeg.ARM64.readWords,
    ← byteView_read64] using same

#print axioms copied_preserves_words
#print axioms copied_words
#print axioms copied_word
end Crypto.BlsG1Neg.X86Profiles
