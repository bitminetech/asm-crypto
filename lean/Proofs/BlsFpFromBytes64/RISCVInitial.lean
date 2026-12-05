import Proofs.BlsFpFromBytes64.RISCVOperands

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside read8_of_cell)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice disjoint_subsets)

def initialized (s : CPU) : CPU := execute zeroPath (execute loadInput (captured s))

theorem captured_source (s : CPU) : (captured s).reg 18 = s.reg 11 := by
  change (((framed s).put 9 (s.reg 10)).put 18 (s.reg 11)).reg 18 = _
  rw [Crypto.RISCV64.reg_put]
  rfl

theorem captured_destination (s : CPU) : (captured s).reg 9 = s.reg 10 := by
  change (((framed s).put 9 (s.reg 10)).put 18 (s.reg 11)).reg 9 = _
  simp (config := {decide := true}) [Crypto.RISCV64.reg_put]

theorem captured_stack (s : CPU) : (captured s).reg 2 = s.reg 2 - 256#64 := by
  change (((framed s).put 9 (s.reg 10)).put 18 (s.reg 11)).reg 2 = _
  rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide),
    Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide)]
  change (s.put 2 (s.reg 2 - 256#64)).reg 2 = _
  rw [Crypto.RISCV64.reg_put]
  rfl

theorem local_area_base (s : CPU) : (localArea s).base = s.reg 2 - 256#64 := by
  rw [localArea, stack, stackRegion_slice _ _ _ _ (by decide)]

theorem saved_area_base (s : CPU) : (savedArea s).base = s.reg 2 - 112#64 := by
  rw [savedArea, stack, stackRegion_slice _ _ _ _ (by decide)]

private theorem spill_outside (s : CPU) (m : Arm64.Memory) (p : Addr)
    (slots : List (Reg × Nat))
    (safe : ∀ slot ∈ slots, 8 ≤ (p - (s.reg 2 + BitVec.ofNat 64 (144 + 8 * slot.2))).toNat) :
    ((slots.foldl (fun mem (r, i) =>
      mem.write64 (s.reg 2 + BitVec.ofNat 64 (144 + 8 * i)) (s.reg r)) m).cells p) = m.cells p := by
  induction slots generalizing m with
  | nil => rfl
  | cons slot slots ih =>
    cases slot with
    | mk r i =>
      simp only [List.foldl_cons]
      rw [ih _ (fun slot member => safe slot (List.mem_cons_of_mem _ member))]
      exact write64_cells_outside _ _ _ _ (safe (r, i) (List.mem_cons_self ..))

theorem capture_outside {base : Addr} (c : Invocation base) (p : Addr)
    (outside : ¬(stack c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  change (spill (reserve c.cpu) saved.zipIdx).cells p = _
  apply spill_outside
  intro slot member
  obtain ⟨r, i⟩ := slot
  have slotBounds : ∀ slot ∈ saved.zipIdx, slot.2 < 13 := by decide +kernel
  have small := slotBounds (r, i) member
  have addr : (reserve c.cpu).reg 2 + BitVec.ofNat 64 (144 + 8 * i) =
      (savedArea c.cpu).base + BitVec.ofNat 64 (8 * i) := by
    rw [saved_area_base, BitVec.ofNat_add]
    have reserved : (reserve c.cpu).reg 2 = c.cpu.reg 2 - 256#64 := by
      change (c.cpu.put 2 (c.cpu.reg 2 - 256#64)).reg 2 = _
      rw [Crypto.RISCV64.reg_put]
      rfl
    rw [reserved, ← BitVec.add_assoc]
    congr 1
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [addr]
  have valid := regionSlice_valid (stack c.cpu) 224 104 c.stackValid (by change _ ≤ 336; decide)
  have sub := regionSlice_inside (stack c.cpu) 224 104 c.stackValid (by change _ ≤ 336; decide) p
  apply caller_outside_delta _ (regionSlice_valid (savedArea c.cpu) (8 * i) 8 valid (by change _ ≤ 104; omega))
  exact fun h => outside (sub (regionSlice_inside _ _ _ valid (by change _ ≤ 104; omega) p h))

theorem captured_input {base : Addr} (c : Invocation base) :
    inputAt (captured c.cpu).mem (input c.cpu).base = inputAt c.cpu.mem (input c.cpu).base := by
  apply inputs_agree
  intro i fits
  apply read8_of_cell
  apply capture_outside c
  exact fun hit => c.stackInput _ ⟨hit, caller_region_contains_offset _ c.inputValid _ fits⟩

theorem load_window {base : Addr} (c : Invocation base) : LoadWindow (captured c.cpu) := by
  constructor
  · simpa only [captured_source] using c.inputValid
  · rw [captured_stack]
    have h := regionSlice_valid (stack c.cpu) 80 96 c.stackValid (by change _ ≤ 336; decide)
    rw [stack, stackRegion_slice _ _ _ _ (by decide)] at h
    exact h
  · rw [captured_stack, captured_source]
    apply disjoint_subsets c.stackInput (c := ⟨c.cpu.reg 2 - 256#64, 96⟩)
    · have h := regionSlice_inside (stack c.cpu) 80 96 c.stackValid (by change _ ≤ 336; decide)
      rw [stack, stackRegion_slice _ _ _ _ (by decide)] at h
      exact h
    · exact fun _ h => h

theorem operands_pc (s : CPU) (n : Nat) :
    (operandsAfter s n).pc = s.pc + BitVec.ofNat 64 (76 * n) := by
  induction n with
  | zero => simp [operandsAfter]
  | succ n ih =>
    rw [advance_operands]
    change (operandsAfter s n).pc + 76#64 = _
    rw [ih, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

structure Initialized (s t : CPU) : Prop where
  memory : t.mem = encodedLocals (captured s).mem (input s).base (localArea s).base 12
  stack : t.reg 2 = (localArea s).base
  destination : t.reg 9 = (output s).base
  source : t.reg 18 = (input s).base
  pc : t.pc = s.pc + 658#64

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3800000 in
theorem initialized_facts {base : Addr} (c : Invocation base) : Initialized c.cpu (initialized c.cpu) := by
  let s := captured c.cpu
  let ready := operandsAfter s 8
  have frame := load_window c
  have clear := zero_path_effect ready
  rw [initialized, show execute loadInput s = operandsAfter s 8 from load_operands s 8 (by decide)]
  have sp : ready.reg 2 = (localArea c.cpu).base := by
    rw [show ready.reg 2 = s.reg 2 from operands_register s 8 (by decide) 2 (by decide) (by decide),
      captured_stack, local_area_base]
  have dest := operands_register s 8 (by decide) 9 (by decide) (by decide)
  have source := operands_register s 8 (by decide) 18 (by decide) (by decide)
  refine ⟨?_, clear.stack.trans sp,
    clear.destination.trans (dest.trans (captured_destination c.cpu)),
    clear.source.trans (source.trans (captured_source c.cpu)), ?_⟩
  · rw [clear.memory, zeroedMemory, show ready.mem = _ from operand_memory s frame 8 (by decide),
      sp, local_area_base, captured_source, captured_stack]
    rfl
  · rw [clear.pc, show ready.pc = _ from operands_pc s 8]
    change c.cpu.pc + 32#64 + 608#64 + 18#64 = _
    simp [BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.BlsFpFromBytes64.RISCV64
