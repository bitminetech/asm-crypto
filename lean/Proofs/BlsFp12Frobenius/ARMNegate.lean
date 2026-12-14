import Proofs.BlsFp12Frobenius.ARMCopy
import Proofs.BlsFp12Frobenius.ARMControl

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Add.ARM64 (original_words lowOutside words_from_read)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg (Words negateWords)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open Crypto.BlsFpNeg.ARM64.Standard.Actual (Operands)
open Crypto.BlsFpNeg.ARM64.Standard (entryMoves)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.ChaCha20.ARM64 (execute)

theorem stored_pair (memory : Arm64.Memory) (base : Word) (lo hi : Words) :
    readFp2 (writeWords (writeWords memory base lo) (base + 48#64) hi) base = ⟨lo, hi⟩ := by
  let first := writeWords memory base lo
  let both := writeWords first (base + 48#64) hi
  apply congrArg₂ Coefficients.mk
  · rw [show readWords both base = readWords first base from original_words first (base + 48#64) base hi (lowOutside base)]
    apply words_from_read
    intro i
    exact writeWords_word memory base (nthWord lo) 6 i.val i.isLt (by decide)
  · apply words_from_read
    intro i
    exact writeWords_word first (base + 48#64) (nthWord hi) 6 i.val i.isLt (by decide)

def callReady (s : Arm64.State) := execute callNegate (runDecoded readyNegate s)

theorem negate_arguments (s : Arm64.State) :
    (callReady s).readReg64 .x1 = s.sp + 48#64 ∧
    (callReady s).readReg64 .x0 = source s + 48#64 ∧
    (callReady s).mem = s.mem ∧ (callReady s).sp = s.sp ∧ (callReady s).status = s.status := by
  have h := prepareNegate_effect s
  rw [callReady, callNegate, Crypto.Poly1305.ARM64.call_state]
  simp [Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

def negateCopied (s : Arm64.State) := runDecoded BlsFpNeg.ARM64.Standard.Actual.fullCode (callReady s)

theorem conjugated (s : Arm64.State) (initial : Arm64.Memory) (lo hi : Words)
    (lower : s.mem = writeWords initial s.sp lo)
    (upper : readWords s.mem (source s + 48#64) = hi)
    (ops : Operands (runDecoded entryMoves (callReady s))) (valid : hi.value < BlsFpNeg.modulus) :
    let out := negateCopied s
    out.mem = writeWords (writeWords initial s.sp lo) (s.sp + 48#64) (negateWords hi) ∧
      readFp2 out.mem s.sp = ⟨lo, negateWords hi⟩ ∧
      out.pc = (callReady s).readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status := by
  obtain ⟨dst, src, mem, sp, live⟩ := negate_arguments s
  have hread : BlsFpNeg.ARM64.Standard.Actual.readWords (callReady s).mem ((callReady s).readReg64 .x0) = hi := by
    rw [mem, src]; exact upper
  have run := BlsFpNeg.ARM64.Standard.Actual.entry_serial (callReady s) ops (by rw [hread]; exact valid)
  dsimp only at run ⊢
  rw [hread, mem, dst, lower] at run
  have written : (negateCopied s).mem = _ := run.1
  refine ⟨written, ?_, run.2.1, run.2.2.1.trans sp, run.2.2.2.1.trans live⟩
  rw [written]
  exact stored_pair initial s.sp lo _

end Crypto.BlsFp12Frobenius.ARM64
