import Proofs.BlsFp2NegStandard.RISCVOutput
import Proofs.BlsFp2NegStandard.RISCVBorrow
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp2NegStandard.RISCV64

open Crypto.Baseline
open Crypto.BlsFp2Add (Coefficients)
open Crypto.RISCV64 (CPU Addr Access Reg Memory BorrowAgreement MemorySchedule memoryEvent)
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

open Crypto.BlsFp2Add.RISCV64 (reservedMemory)

attribute [local irreducible] readCoefficients subtracted destination stack
  resultMemory firstMemory reservedMemory

private theorem reference_value (s : CPU) (b : Boundary s) :
    (subtracted s).values = expected s := by
  unfold subtracted expected
  exact coefficients_ethlib _ b.canonicalLeft

private theorem result_frame (s : CPU) (b : Boundary s) (p : Addr)
    (dst : ¬(destination s).Contains p) (stk : ¬(stack s).Contains p) :
    (resultMemory s).cells p = s.mem.cells p := by
  have outputOutside : 96 ≤ (p - (destination s).base).toNat := by
    simpa only [destination] using caller_outside_delta _ b.dstValid p dst
  have stackOutside : 112 ≤ (p - (stack s).base).toNat := by
    simpa only [stack] using caller_outside_delta _ b.stackValid p stk
  calc
    _ = (firstMemory s).cells p := by
      unfold resultMemory
      exact writeWords_outside (firstMemory s) ((destination s).base + 48#64)
        (nthWord (subtracted s).c1) 6 p (high_distance outputOutside)
    _ = (reservedMemory s).cells p := by
      unfold firstMemory
      exact writeWords_outside (reservedMemory s) (destination s).base
        (nthWord (subtracted s).c0) 6 p (Nat.le_trans (by decide : 48 ≤ 96) outputOutside)
    _ = _ := by
      unfold reservedMemory
      unfold stack at stackOutside
      exact writeWords_outside s.mem (Crypto.Poly1305.RISCV64.savedBase s)
        (fun i => s.reg (frameSlot i).register) 13 p
        (Nat.le_trans (by decide : 104 ≤ 112) stackOutside)

set_option maxRecDepth 8192 in
theorem result_of {base : Addr} (c : Invocation base) {final out : CPU}
    (agreement : BorrowAgreement (scopeAt c.cpu).protected final out) (serial : Outcome c.cpu final) :
    Result c out := by
  have words : readCoefficients out.mem (destination c.cpu).base = subtracted c.cpu :=
    (read_agreement c agreement).trans
      ((congrArg (fun m => readCoefficients m (destination c.cpu).base) serial.memory).trans
        (serial_words c.cpu))
  have reg (r : Reg) : out.reg r = final.reg r := by simp only [CPU.reg, agreement.registers]
  refine ⟨(congrArg Coefficients.values words).trans (reference_value c.cpu c.boundary),
    (reg _).trans serial.statusCode, fun r h => (reg r).trans (serial.fixed r h),
    agreement.pc.symm.trans serial.pc, (reg _).trans serial.stack, fun i => (reg _).trans (serial.restored i), ?_⟩
  intro p held dst stk
  exact (agreement.memory p held).symm.trans
    ((congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) serial.memory).trans (result_frame c.cpu c.boundary p dst stk))

end Crypto.BlsFp2NegStandard.RISCV64
