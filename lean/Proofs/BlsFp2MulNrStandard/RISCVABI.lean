import Proofs.BlsFp2MulNrStandard.RISCVRun

namespace Crypto.BlsFp2MulNrStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg reg_put)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_keeps_register)
open Crypto.BlsFpSub.RISCV64.Standard (fullCode)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp2Add.RISCV64 (high_distance)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem laneLow (r : Region) : (lane r false).base = r.base := by
  change r.base + 0#64 = _
  rw [BitVec.add_zero]

theorem laneHigh (r : Region) : (lane r true).base = r.base + 48#64 := rfl

theorem output_frame {base : Addr} (c : Resources base) (p : Addr)
    (outside : ¬(destination c.cpu).Contains p) :
    (finalMemory c.cpu).cells p = (frameMemory c.cpu).cells p := by
  have far : 96 ≤ (p - (destination c.cpu).base).toNat :=
    caller_outside_delta _ c.outExtent p outside
  unfold finalMemory firstMemory
  rw [folded_write, folded_write, laneHigh, writeWords_outside _ _ _ _ _ (high_distance far)]
  exact writeWords_outside _ _ _ _ _ (by omega)

theorem frame_word {base : Addr} (c : Resources base) (i : Fin 4) :
    (finalMemory c.cpu).read64 ((stack c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = frameWord c.cpu i.val := by
  have word := writeWords_word c.cpu.mem (frameBase c.cpu) (frameWord c.cpu) 4 i.val i.isLt (by decide)
  apply Eq.trans _ word
  apply read64_eq_of_cells
  intro j
  apply output_frame c
  intro inOut
  apply c.stackSepOut _ ⟨?_, inOut⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.stackReadable.extent
  have := i.isLt
  have := j.isLt
  change 8 * (i.val : Nat) + j.val < 32
  omega

def saved : List Reg := [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

private theorem wrapper_keeps (ops : List Op) (targets : List Reg)
    (checked : ops.all (fun op => op.registerTarget.all targets.contains) = true)
    (s : CPU) (r : Reg) (outside : r ∉ targets) : (runDecoded ops s).reg r = s.reg r := by
  apply run_keeps_register
  intro op member hit
  have inTargets := List.all_eq_true.mp checked op member
  rw [hit, Option.all_some] at inTargets
  exact outside (List.contains_iff_mem.mp inTargets)

private theorem restored_values (t : CPU) :
    (returned t).reg 1#5 = t.mem.read64 (t.reg 2#5) ∧
    (returned t).reg 2#5 = t.reg 2#5 + 32#64 ∧
    (returned t).reg 9#5 = t.mem.read64 (t.reg 2#5 + 8#64) ∧
    (returned t).reg 18#5 = t.mem.read64 (t.reg 2#5 + 16#64) ∧
    (returned t).reg 19#5 = t.mem.read64 (t.reg 2#5 + 24#64) := by
  simp (config := {decide := true}) [returned, reg_put, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]

attribute [local irreducible] lowDone highDone fullCode

open private preserves_registers clobbers from Proofs.BlsFpSub.RISCVStandardEqual in
private theorem other_regs (s : CPU) (r : Reg) (keep : r ∈ saved)
    (outside : r ∉ ([1, 2, 9, 18, 19] : List Reg)) :
    (native s).reg r = s.reg r := by
  have branch : r ≠ 1#5 := fun h => outside (h ▸ List.mem_cons_self)
  have child (x : CPU) : (runDecoded fullCode x).reg r = x.reg r := by
    apply preserves_registers
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at keep
    rcases keep with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst r <;> decide +kernel
  have entry : (entered s).reg r = s.reg r := by
    rw [← enter_effect]
    apply wrapper_keeps enter [2,9,18,19,11,12] (by decide +kernel)
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at keep
    rcases keep with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst r <;> first | contradiction | decide +kernel
  have middleOnly : (middle s).reg r = (lowDone s).reg r := by
    apply middle_keeps
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at keep
    rcases keep with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst r <;> decide +kernel
  have lo : (lowDone s).reg r = (lowEntry s).reg r := by
    unfold lowDone
    exact child _
  have hi : (highDone s).reg r = (highEntry s).reg r := by
    unfold highDone
    apply Crypto.BlsFpAdd.RISCV64.Standard.preserves_registers
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at keep
    rcases keep with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst r <;> decide +kernel
  unfold native
  rw [← leave_effect, wrapper_keeps leave [1,2,9,18,19] (by decide +kernel) _ _ outside,
    hi, highEntry, branch_preserves_reg _ _ _ _ branch, middleOnly, lo, lowEntry,
    branch_preserves_reg _ _ _ _ branch, entry]

structure SerialResult (s out : CPU) : Prop where
  mem : out.mem = finalMemory s
  pc : out.pc = s.reg 1#5
  zero : out.reg 10#5 = 0#64
  registers : ∀ r ∈ saved, out.reg r = s.reg r
  unchanged : ∀ p, ¬(scope s).exclusive p → out.mem.cells p = s.mem.cells p

theorem serial_result {base : Addr} (c : Resources base) : SerialResult c.cpu (native c.cpu) := by
  let s := c.cpu
  let t := highDone s
  have lo : ScalarResult s false (lowDone s) := by
    unfold lowDone
    exact sub_result c (lower_ready s)
  have hi : ScalarResult s true t := by
    unfold t highDone
    exact add_result c (higher_ready lo)
  have mem : (native s).mem = finalMemory s := by
    change t.mem = _
    exact hi.mem.trans (if_pos rfl)
  have slot (i : Fin 4) :
      t.mem.read64 (t.reg 2#5 + BitVec.ofNat 64 (8 * (i.val : Nat))) = frameWord s i.val := by
    rw [hi.sp, hi.mem]
    exact frame_word c i
  have link : t.mem.read64 (t.reg 2#5) = s.reg 1#5 := by
    simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] using slot 0
  have status : (native s).reg 10#5 = t.reg 10#5 := by
    unfold native
    rw [← leave_effect]
    exact wrapper_keeps leave [1,2,9,18,19] (by decide +kernel) _ _ (by decide)
  refine ⟨mem, ?_, status.trans hi.zero, ?_, ?_⟩
  · change t.mem.read64 (t.reg 2#5 + 0#64) &&& ~~~1#64 = _
    rw [BitVec.add_zero, link]
    exact aligned_link _ c.linkAligned
  · intro r keep
    by_cases outside : r ∉ ([1,2,9,18,19] : List Reg)
    · exact other_regs s r keep outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, Classical.not_not] at outside
    rcases outside with eq | eq | eq | eq | eq <;> subst r
    · exact (restored_values t).1.trans link
    · refine (restored_values t).2.1.trans ?_
      rw [hi.sp]
      exact BitVec.sub_add_cancel _ _
    · exact (restored_values t).2.2.1.trans (slot 1)
    · exact (restored_values t).2.2.2.1.trans (slot 2)
    · exact (restored_values t).2.2.2.2.trans (slot 3)
  · intro p apart
    rw [mem, output_frame c p (fun h => apart (.inr h))]
    apply writeWords_outside
    exact caller_outside_delta _ c.stackReadable.extent p (fun h => apart (.inl h))

end Crypto.BlsFp2MulNrStandard.RISCV64
