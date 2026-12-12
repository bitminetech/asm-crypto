import Proofs.BlsFp6AddStandard.RISCVResult

namespace Crypto.BlsFp6AddStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Addr reg_put)
open Crypto.BlsFp2AddStandard.RISCV64 (entered returned frameBase frameWord enter_effect leave_effect enter leave)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_keeps_register)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

attribute [local irreducible] Crypto.BlsFp2AddStandard.RISCV64.native

theorem Run.saved_slot {base : Addr} (c : Resources base) (r : Run c.cpu) (i : Fin 4) :
    (native (highEntry c.cpu)).mem.read64 ((upper c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      frameWord c.cpu i.val := by
  have word := writeWords_word c.cpu.mem (frameBase c.cpu) (frameWord c.cpu) 4 i.val i.isLt (by decide)
  apply Eq.trans _ word
  rw [show frameBase c.cpu = (upper c.cpu).base from (upper_base c.cpu).symm]
  apply read64_eq_of_cells
  intro j
  let p := (upper c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have top : (upper c.cpu).Contains p := by
    unfold p
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _
      (regionSlice_valid _ 32 32 c.stackReadable.extent (by change 64 ≤ 64; decide)) _
      (by change _ < 32; have := i.isLt; have := j.isLt; omega)
  have notLow : ¬ (lower c.cpu).Contains p := fun hit =>
    regionSlices_disjoint _ 0 32 32 32 c.stackReadable.extent (by decide)
      (by change 64 ≤ 64; decide) p ⟨hit,top⟩
  have notOut (n : Fin 3) : ¬ (lane (destination c.cpu) n).Contains p := fun hit =>
    c.stackSepOut p ⟨regionSlice_inside _ 32 32 c.stackReadable.extent
      (by change 64 ≤ 64; decide) p top, lane_inside rfl c.outExtent n hit⟩
  change (native (highEntry c.cpu)).mem.cells p = _
  rw [child_keeps r.high r.res2 notLow (notOut 2)]
  unfold highEntry highReady
  rw [cross_mem, child_keeps r.mid r.res1 notLow (notOut 1)]
  unfold midEntry midReady
  rw [cross_mem, child_keeps r.low r.res0 notLow (notOut 0)]
  unfold lowEntry invoked
  change ((entered c.cpu).put 1#5 (resume c.cpu.pc 0)).mem.cells p = _
  rw [Crypto.RISCV64.memory_put, upper_base]
  simp [p, upper_base, entered, frameBase, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, Crypto.RISCV64.memory_put]

private theorem wrapper_keeps (ops : List Op) (targets : List Reg)
    (checked : ops.all (fun op => op.registerTarget.all targets.contains) = true)
    (s : CPU) (r : Reg) (outside : r ∉ targets) : (runDecoded ops s).reg r = s.reg r := by
  apply run_keeps_register
  intro op member hit
  have inTargets := List.all_eq_true.mp checked op member
  rw [hit, Option.all_some] at inTargets
  exact outside (List.contains_iff_mem.mp inTargets)

private theorem read_restored (t : CPU) :
    (returned t).reg 1#5 = t.mem.read64 (t.reg 2#5) ∧
    (returned t).reg 2#5 = t.reg 2#5 + 32#64 ∧
    (returned t).reg 9#5 = t.mem.read64 (t.reg 2#5 + 8#64) ∧
    (returned t).reg 18#5 = t.mem.read64 (t.reg 2#5 + 16#64) ∧
    (returned t).reg 19#5 = t.mem.read64 (t.reg 2#5 + 24#64) := by
  simp (config := {decide := true}) [returned, reg_put, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]

private theorem return_pc (t : CPU) : (returned t).pc = t.mem.read64 (t.reg 2#5) &&& ~~~1#64 := by simp [returned]

theorem Run.sp {base : Addr} {c : Resources base} (r : Run c.cpu) :
    (native (highEntry c.cpu)).reg 2#5 = (upper c.cpu).base :=
  (r.res2.registers 2 (by decide)).trans r.high.sp

theorem Run.pc {base : Addr} (c : Resources base) (r : Run c.cpu) :
    (finish c.cpu).pc = c.cpu.reg 1#5 := by
  unfold finish
  rw [return_pc, r.sp]
  have word := r.saved_slot c 0
  change (native (highEntry c.cpu)).mem.read64 ((upper c.cpu).base + 0#64) = _ at word
  rw [BitVec.add_zero] at word
  rw [word]
  exact aligned_link _ c.linkAligned

theorem Run.zero {base : Addr} {c : Resources base} (r : Run c.cpu) :
    (finish c.cpu).reg 10#5 = 0#64 := by
  unfold finish
  rw [← leave_effect, wrapper_keeps leave [1,2,9,18,19] (by decide +kernel) _ _ (by decide)]
  exact r.res2.zero

theorem Run.registers {base : Addr} (c : Resources base) (r : Run c.cpu) (reg : Reg) (held : reg ∈ saved) :
    (finish c.cpu).reg reg = c.cpu.reg reg := by
  by_cases found : reg ∈ ([1,2,9,18,19] : List Reg)
  · have sp := r.sp
    have slots := read_restored (native (highEntry c.cpu))
    have w0 := r.saved_slot c 0
    change (native (highEntry c.cpu)).mem.read64 ((upper c.cpu).base + 0#64) = c.cpu.reg 1#5 at w0
    rw [BitVec.add_zero] at w0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at found
    unfold finish
    rcases found with h | h | h | h | h <;> subst reg
    · change (returned _).reg 1#5 = c.cpu.reg 1#5
      exact slots.1.trans (by rw [sp,w0])
    · change (returned _).reg 2#5 = c.cpu.reg 2#5
      rw [slots.2.1, sp, upper_base]
      bv_omega
    · change (returned _).reg 9#5 = c.cpu.reg 9#5
      exact slots.2.2.1.trans (by rw [sp]; exact r.saved_slot c 1)
    · change (returned _).reg 18#5 = c.cpu.reg 18#5
      exact slots.2.2.2.1.trans (by rw [sp]; exact r.saved_slot c 2)
    · change (returned _).reg 19#5 = c.cpu.reg 19#5
      exact slots.2.2.2.2.trans (by rw [sp]; exact r.saved_slot c 3)
  · have notLink : reg ≠ 1#5 := fun hit => found (hit ▸ List.mem_cons_self)
    have expansion_safe : reg ≠ 10#5 ∧ reg ≠ 11#5 ∧ reg ≠ 12#5 := by
      have baseList := held
      simp only [saved, Crypto.BlsFp2AddStandard.RISCV64.saved, List.mem_cons, List.not_mem_nil, or_false] at baseList
      rcases baseList with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        subst reg <;> decide
    have entry : (entered c.cpu).reg reg = c.cpu.reg reg := by
      rw [← enter_effect]
      apply wrapper_keeps enter [2,9,18,19] (by decide +kernel)
      exact fun hit => found (List.mem_cons_of_mem _ hit)
    unfold finish
    rw [← leave_effect, wrapper_keeps leave [1,2,9,18,19] (by decide +kernel) _ _ found,
      r.res2.registers reg held]
    unfold highEntry highReady
    rw [branch_preserves_reg _ _ _ _ notLink, expansion_keeps _ _ _ expansion_safe, r.res1.registers reg held]
    unfold midEntry midReady
    rw [branch_preserves_reg _ _ _ _ notLink, expansion_keeps _ _ _ expansion_safe, r.res0.registers reg held]
    unfold lowEntry
    rw [branch_preserves_reg _ _ _ _ notLink, entry]

end Crypto.BlsFp6AddStandard.RISCV64
