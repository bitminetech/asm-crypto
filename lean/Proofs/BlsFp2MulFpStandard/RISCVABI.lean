import Proofs.BlsFp2MulFpStandard.RISCVRun

namespace Crypto.BlsFp2MulFpStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg reg_put)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_keeps_register)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul (referenceValue)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpNeg (Words)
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

theorem lower_effect {base : Addr} (c : Resources base) :
    ScalarResult c.cpu false (lowEntry c.cpu) (lowDone c.cpu) := scalar_result c (lower_ready c)

theorem upper_effect {base : Addr} (c : Resources base) :
    ScalarResult c.cpu true (highEntry c.cpu) (highDone c.cpu) :=
  scalar_result c (higher_ready (lower_effect c))

theorem own_slice (s : CPU) : stack s = regionSlice (totalStack s) 80 32 := by
  have eq := ownStack s 0
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at eq
  change (⟨(stack s).base, 32⟩ : Region) = ⟨(totalStack s).base + 80#64, 32⟩
  rw [eq]

attribute [local irreducible] lowDone highDone fullCode

private theorem high_memory (s : CPU) : (highEntry s).mem = (lowDone s).mem := by
  rw [highEntry, launched_mem, middle]
  exact (bridge_facts (lowDone s)).1

theorem frame_word {base : Addr} (c : Resources base) (i : Fin 4) :
    (highDone c.cpu).mem.read64 ((stack c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = frameWord c.cpu i.val := by
  have known := writeWords_word c.cpu.mem (frameBase c.cpu) (frameWord c.cpu) 4 i.val i.isLt (by decide)
  apply Eq.trans _ known
  apply read64_eq_of_cells
  intro j
  let p := (stack c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have own : (stack c.cpu).Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ (outer_stack_valid c)
    have := i.isLt
    have := j.isLt
    change 8 * i.val + j.val < 32
    omega
  have child (hi : Bool) (t : CPU) (ready : Ready c.cpu hi t) : ¬(stackRegion t).Contains p := by
    rw [child_stack_eq ready]
    have own' := own
    rw [own_slice] at own'
    exact fun h => regionSlices_disjoint (totalStack c.cpu) 0 80 80 32 c.stackReadable.extent
      (by decide) (by change 80 + 32 ≤ 112; decide) p ⟨h, own'⟩
  have dst (hi : Bool) (t : CPU) (ready : Ready c.cpu hi t) :
      ¬(Crypto.BlsFpMul.RISCV64.StandardCall.resultRegion t).Contains p :=
    fun h => c.stackSepOut p ⟨outer_stack_in c own, child_output_in c ready h⟩
  have low := lower_ready c
  have high := higher_ready (lower_effect c)
  have first := (lower_effect c).frame p (child false _ low) (dst false _ low)
  have last := (upper_effect c).frame p (child true _ high) (dst true _ high)
  have middle : (highEntry c.cpu).mem = (lowDone c.cpu).mem := high_memory _
  exact last.trans ((congrArg (fun m => m.cells p) middle).trans first)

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

private theorem other_regs {base : Addr} (c : Resources base) (r : Reg) (keep : r ∈ saved)
    (outside : r ∉ ([1, 2, 9, 18, 19] : List Reg)) :
    (native c.cpu).reg r = c.cpu.reg r := by
  let s := c.cpu
  have branch : r ≠ 1#5 := fun h => outside (h ▸ List.mem_cons_self)
  have any : r ∈ ([3,4,8,9,18,19,20,21,22,23,24,25,26,27] : List Reg) := by
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at keep
    rcases keep with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> first | contradiction | decide
  have entry : (entered s).reg r = s.reg r := by
    rw [← enter_effect]
    apply wrapper_keeps enter [2,9,18,19] (by decide +kernel)
    exact fun hit => outside (List.mem_cons_of_mem _ hit)
  have middleOnly : (middle s).reg r = (lowDone s).reg r := by
    apply middle_keeps
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at keep
    rcases keep with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst r <;> decide +kernel
  have lo : (lowDone s).reg r = (lowEntry s).reg r := (lower_effect c).preserved _ any
  have hi : (highDone s).reg r = (highEntry s).reg r := (upper_effect c).preserved _ any
  unfold native
  rw [← leave_effect, wrapper_keeps leave [1,2,9,18,19] (by decide +kernel) _ _ outside,
    hi, highEntry, branch_preserves_reg _ _ _ _ branch, middleOnly, lo, lowEntry,
    branch_preserves_reg _ _ _ _ branch, entry]

structure SerialResult (s out : CPU) : Prop where
  result : ∀ hi, (readLimbs out.mem (lane (destination s) hi).base).value =
    referenceValue (readLimbs s.mem (lane (left s) hi).base).value (readLimbs s.mem (right s).base).value
  pc : out.pc = s.reg 1#5
  zero : out.reg 10#5 = 0#64
  registers : ∀ r ∈ saved, out.reg r = s.reg r
  unchanged : ∀ p, ¬(scope s).exclusive p → out.mem.cells p = s.mem.cells p

theorem serial_result {base : Addr} (c : Resources base) : SerialResult c.cpu (native c.cpu) := by
  let s := c.cpu
  let t := highDone s
  have lo := lower_effect c
  have hi := upper_effect c
  have same : (native s).mem = t.mem := rfl
  have slot (i : Fin 4) :
      t.mem.read64 (t.reg 2#5 + BitVec.ofNat 64 (8 * (i.val : Nat))) = frameWord s i.val := by
    rw [hi.sp]
    exact frame_word c i
  have link : t.mem.read64 (t.reg 2#5) = s.reg 1#5 := by
    simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] using slot 0
  have status : (native s).reg 10#5 = t.reg 10#5 := by
    unfold native
    rw [← leave_effect]
    exact wrapper_keeps leave [1,2,9,18,19] (by decide +kernel) _ _ (by decide)
  refine ⟨?_, ?_, status.trans hi.zero, ?_, ?_⟩
  · intro upper
    cases upper
    · have ready := higher_ready lo
      have reg := child_results c ready
      rw [same]
      have words : readLimbs t.mem (lane (destination s) false).base =
          readLimbs (lowDone s).mem (lane (destination s) false).base := by
        apply read_limbs_agrees _ _ _ (lane_valid rfl c.outExtent false)
        · intro p hp
          have outputByte := lane_inside rfl c.outExtent false hp
          exact (hi.frame p (fun h => c.stackSepOut p ⟨child_stack_in c ready h, outputByte⟩)
            (fun h => regionSlices_disjoint (destination s) 0 48 48 48 c.outExtent
              (by decide) (by change 48 + 48 ≤ 96; decide) p ⟨hp, by rw [reg] at h; exact h⟩)).trans
              (congrArg (fun m => m.cells p) (high_memory s))
        · change 48 ≤ 48
          decide
      exact (congrArg Words.value words).trans lo.value
    · exact hi.value
  · change t.mem.read64 (t.reg 2#5 + 0#64) &&& ~~~1#64 = _
    rw [BitVec.add_zero, link]
    exact aligned_link _ c.linkAligned
  · intro r keep
    by_cases outside : r ∉ ([1,2,9,18,19] : List Reg)
    · exact other_regs c r keep outside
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
    exact hi.before p (fun h => apart (.inl h)) (fun h => apart (.inr h))

end Crypto.BlsFp2MulFpStandard.RISCV64
