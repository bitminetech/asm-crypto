import Proofs.BlsG1AddAffine.RISCVStart
import Proofs.BlsFp12Conjugate.RISCVPath

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero reg_put reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (observations observations_append runDecoded run_core DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion source_word)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy target copy_iteration copyLoop copyData copyControl copy_parts)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sized_phase_grants)
open Crypto.AES128CTR.RISCV64 (linear_run_pc)
open Crypto.BlsFp2Add.RISCV64 (no_windows)

structure CopyEffect (s out : CPU) (total n : Nat) : Prop where
  memory : out.mem = copyWords s.mem (target s) (BlsFp12Conjugate.RISCV64.source s) n
  pc : out.pc = (if n = total then s.pc + 18#64 else s.pc)
  src : BlsFp12Conjugate.RISCV64.source out = BlsFp12Conjugate.RISCV64.source s + BitVec.ofNat 64 (8 * n)
  dst : target out = target s + BitVec.ofNat 64 (8 * n)
  count : out.reg 7#5 = BitVec.ofNat 64 total - BitVec.ofNat 64 n
  stack : out.reg 2#5 = s.reg 2#5
  dstSaved : out.reg 9#5 = s.reg 9#5
  srcSaved : out.reg 18#5 = s.reg 18#5

private theorem last_word (total n : Nat) (totalBound : total ≤ 18) (fit : n < total) :
    (BitVec.ofNat 64 total - BitVec.ofNat 64 n = 1#64) ↔ n + 1 = total := by
  constructor
  · intro h
    have restored := BitVec.sub_add_cancel (BitVec.ofNat 64 total) (BitVec.ofNat 64 n)
    rw [h, BitVec.add_comm] at restored
    change BitVec.ofNat 64 n + BitVec.ofNat 64 1 = _ at restored
    rw [← BitVec.ofNat_add] at restored
    have same := congrArg BitVec.toNat restored
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n + 1 < 2^64), Nat.mod_eq_of_lt (by omega : total < 2^64)] at same
    exact same
  · intro h
    rw [← h, BitVec.ofNat_add, BitVec.add_comm]
    exact BitVec.add_sub_cancel _ _

set_option maxRecDepth 10000 in
theorem copy_prefix_effect (s : CPU) (total : Nat) (positive : 0 < total) (bounded : total ≤ 18)
    (initial : s.reg 7#5 = BitVec.ofNat 64 total)
    (d : (copiedRegion (target s ) total).Valid) (r : (copiedRegion (BlsFp12Conjugate.RISCV64.source s ) total).Valid)
    (shares : target s = BlsFp12Conjugate.RISCV64.source s ∨ (copiedRegion (target s ) total).Disjoint (copiedRegion (BlsFp12Conjugate.RISCV64.source s) total))
    (n : Nat) (fits : n ≤ total) : CopyEffect s (runCopy s n) total n := by
  induction n with
  | zero => exact ⟨rfl, by simp [runCopy, Nat.ne_of_lt positive], by simp [runCopy], by simp [runCopy], by simpa using initial, rfl, rfl, rfl⟩
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := runCopy s n
    obtain ⟨mem, src, dst, counter, pc, stack, savedDst, savedSrc⟩ := copy_iteration mid
    have stepCount : n < total := by omega
    change CopyEffect s (runDecoded copyLoop mid) total (n + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, stack.trans earlier.stack,
      savedDst.trans earlier.dstSaved, savedSrc.trans earlier.srcSaved⟩
    · rw [mem, earlier.dst, earlier.src, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) stepCount]
      rfl
    · rw [pc, earlier.pc, if_neg (by omega : n ≠ total), earlier.count]
      by_cases last : n + 1 = total
      · simp only [if_pos last, if_pos ((last_word _ _ bounded stepCount).mpr last)]
      · simp only [if_neg last, if_neg (mt (last_word _ _ bounded stepCount).mp last)]
    · rw [src, earlier.src, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, earlier.dst, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [counter, earlier.count, BitVec.sub_sub, BitVec.ofNat_add]

theorem copy_loop_path {base : Addr} (c : Invocation base) {start : CPU} {off total : Nat}
    (placement : Placed c.cpu start) (pc : start.pc = c.cpu.pc+BitVec.ofNat 64 off)
    (data : checkFragment riscvInstructions off copyData = true)
    (control : checkFragment riscvInstructions (off+8) copyControl = true)
    (positive : 0 < total) (bounded : total ≤ 18)
    (count : start.reg 7#5 = BitVec.ofNat 64 total)
    (outValid : (copiedRegion (target start) total).Valid)
    (inValid : (copiedRegion (BlsFp12Conjugate.RISCV64.source start) total).Valid)
    (disjoint : (copiedRegion (target start) total).Disjoint
      (copiedRegion (BlsFp12Conjugate.RISCV64.source start) total))
    (read : ReadWindow (copiedRegion (BlsFp12Conjugate.RISCV64.source start) total) start.mem)
    (write : WriteWindow (copiedRegion (target start) total) start.mem)
    (n : Nat) (fits : n ≤ total) :
    Path c.cpu start (BlsFp12Conjugate.RISCV64.loopObservations start n) (runCopy start n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let curr := runCopy start n
    have before := ih (by omega)
    have effect := copy_prefix_effect start total positive bounded count outValid inValid (.inr disjoint) n (by omega)
    have here : curr.pc = c.cpu.pc+BitVec.ofNat 64 off := by
      rw [effect.pc, if_neg (by omega : n ≠ total),pc]
    have span : SizedWindows 8 [29] [30] curr := by
      constructor
      · intro r member i aligned room
        have reg : r = 29#5 := by simpa using member
        subst r
        change (Access.read (BlsFp12Conjugate.RISCV64.source curr + BitVec.ofNat 64 i) .double).permitted curr.mem = true
        rw [effect.src,BitVec.add_assoc,← BitVec.ofNat_add]
        exact before.keeps_grant _ (read _ (by omega) (by change (8 * n + i + 8 ≤ 8 * total); omega))
      · intro r member i aligned room
        have reg : r = 30#5 := by simpa using member
        subst r
        change (Access.write (target curr + BitVec.ofNat 64 i) .double).permitted curr.mem = true
        rw [effect.dst,BitVec.add_assoc,← BitVec.ofNat_add]
        exact before.keeps_grant _ (write _ (by omega) (by change (8 * n + i + 8 ≤ 8 * total); omega))
    have placed := before.keeps_placed placement
    have transfer := Path.one placed .wrapper data here
      (sized_phase_grants span BlsFp12Conjugate.RISCV64.copy_checks.2.2.1)
    have atControl : (runDecoded copyData curr).pc = c.cpu.pc+BitVec.ofNat 64 (off+8) := by
      rw [linear_run_pc copyData curr (by decide +kernel),here,BitVec.add_assoc,BitVec.ofNat_add]
      rfl
    have jump := Path.one (transfer.keeps_placed placed) .wrapper control atControl
      (no_windows BlsFp12Conjugate.RISCV64.copy_checks.2.2.2)
    change Path c.cpu start (BlsFp12Conjugate.RISCV64.loopObservations start n ++ observations copyLoop curr)
      (runDecoded copyLoop curr)
    rw [copy_parts,observations_append,Crypto.AES128CTR.RISCV64.run_append]
    exact before.append (transfer.append jump)

end Crypto.BlsG1AddAffine.RISCV64
