import Proofs.BlsFp2NegStandard.RISCVInvocation
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp2NegStandard.RISCV64

open Crypto.Baseline
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Add.RISCV64 (reservedMemory)
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions OwnedTiming PlacedSailTransfer frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2Add.ARM64 (lowOutside original_words words_from_read)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 8192 in
private theorem written_coefficients (m : Crypto.RISCV64.Memory) (p : Word) (low high : Words) :
    readCoefficients (writeWords (writeWords m p low) (p + 48#64) high) p = ⟨low, high⟩ := by
  let first := writeWords m p low
  let both := writeWords first (p + 48#64) high
  have lo : readWords both p = low := by
    rw [show readWords both p = readWords first p from
      original_words first (p + 48#64) p high (lowOutside p)]
    apply words_from_read
    intro i
    exact writeWords_word m p (nthWord low) 6 i.val i.isLt (by decide)
  have hi : readWords both (p + 48#64) = high := by
    apply words_from_read
    intro i
    exact writeWords_word first (p + 48#64) (nthWord high) 6 i.val i.isLt (by decide)
  exact congrArg₂ Coefficients.mk lo hi

theorem serial_words (s : CPU) :
    readCoefficients (resultMemory s) (destination s).base = subtracted s :=
  written_coefficients (reservedMemory s) (destination s).base (subtracted s).c0 (subtracted s).c1

end Crypto.BlsFp2NegStandard.RISCV64
