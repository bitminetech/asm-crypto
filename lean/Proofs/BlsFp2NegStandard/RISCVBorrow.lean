import Proofs.BlsFp2NegStandard.RISCVInvocation
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp2NegStandard.RISCV64

open Crypto.Baseline
open Crypto.BlsFp2Add (Coefficients)
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions OwnedTiming PlacedSailTransfer frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2Add.ARM64 (lowOutside original_words words_from_read)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

theorem read_agreement {base : Addr} (c : Invocation base) {final out : CPU}
    (agreement : BorrowAgreement (scopeAt c.cpu).protected final out) :
    readCoefficients out.mem (destination c.cpu).base = readCoefficients final.mem (destination c.cpu).base := by
  let p := (destination c.cpu).base
  have component (offset : Nat) (fits : offset + 48 ≤ 96) :
      readWords out.mem (p + BitVec.ofNat 64 offset) = readWords final.mem (p + BitVec.ofNat 64 offset) := by
    apply words_from_read
    intro i
    have sameWord :
        out.mem.read64 (p + BitVec.ofNat 64 offset + BitVec.ofNat 64 (8 * i.val)) =
          final.mem.read64 (p + BitVec.ofNat 64 offset + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      apply (agreement.memory _ ?_).symm
      apply Or.inr
      apply Or.inl
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ c.boundary.dstValid
      change offset + (8 * i.val + j.val) < 96
      have iFit := i.isLt
      have jFit := j.isLt
      omega
    rw [sameWord]
    fin_cases i <;> simp [readWords, nthWord, BitVec.add_zero]
  have h0 := component 0 (by decide)
  have h1 := component 48 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  change Coefficients.mk (readWords out.mem p) (readWords out.mem (p + 48#64)) = _
  rw [h0, h1]
  rfl

end Crypto.BlsFp2NegStandard.RISCV64
