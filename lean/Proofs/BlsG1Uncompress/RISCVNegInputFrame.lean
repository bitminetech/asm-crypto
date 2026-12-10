import Proofs.BlsG1Uncompress.RISCVNegCopyResources

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (genericCode writeResult)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)

attribute [local irreducible] negCopied negStandardEntered runDecoded genericCode memoryWords writeResult

theorem neg_copy_preserves_x {base : Addr} {s : CPU}
    (access : NegCopyAccess s) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64)
    (h : NegLocal (negStandardTarget base) (negStandardEntered base (negCopied s))) :
    readWords (runDecoded genericCode (negStandardEntered base (negCopied s))).mem (s.reg 2#5) =
      readWords s.mem (s.reg 2#5) := by
  let copied := negCopied s
  let entered := negStandardEntered base copied
  let final := runDecoded genericCode entered
  have sp : copied.reg 2#5 = s.reg 2#5 := by
    simpa only [copied, negCopied] using (neg_copied_root s access.sourceValid access.destValid access.separate).2
  have cmem : copied.mem = copyWords s.mem (s.reg 2#5 + 144#64) (s.reg 2#5 + 48#64) 6 :=
    by simpa only [copied, negCopied] using (neg_copied_root s access.sourceValid access.destValid access.separate).1
  have regs := neg_standard_entered base copied
  have machine := (standard_neg_replay (neg_local_actual h)).2.1
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have add144 : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have xValid : (Region.mk (s.reg 2#5) 48).Valid := by simp only [Region.Valid]; omega
  have yValid : (Region.mk (s.reg 2#5 + 48#64) 48).Valid := by simp only [Region.Valid, add48]; omega
  have yAway : ∀ p, (Region.mk (s.reg 2#5) 48).Contains p → ¬(Region.mk (s.reg 2#5 + 48#64) 48).Contains p := by
    simp only [Region.Contains, add48]; intros; omega
  have copyAway : ∀ p, (Region.mk (s.reg 2#5) 48).Contains p → ¬(copiedRegion (s.reg 2#5 + 144#64) 6).Contains p := by
    simp only [Region.Contains, copiedRegion, add144]; intros; omega
  apply Crypto.BlsFp12Conjugate.words_agree _ _ xValid
  intro p hit
  have first : final.mem.cells p = copied.mem.cells p := by
    rw [machine, regs.2.2.2.2.1, regs.2.2.2.2.2, sp]
    unfold writeResult
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _
      (Crypto.ARM64.Imported.caller_outside_delta _ yValid p (yAway p hit))
  rw [first, cmem]
  exact Crypto.BlsFp12Conjugate.copied_outside _ _ _ _ access.destValid p (copyAway p hit)

end Crypto.BlsG1Uncompress.RISCV64
