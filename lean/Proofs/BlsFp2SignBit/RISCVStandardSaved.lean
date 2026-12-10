import Proofs.BlsFp2SignBit.RISCVStandardTailGrants

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU reg_put)
open Crypto.BlsFpCanonical.RISCV64 (saved savedReg)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {base : Addr} {c : Invocation base}

theorem saved_address (s : CPU) : (savedFrame s).base = frameBase s + 16#64 := by
  change (stackRegion s).base + 416#64 = _
  rw [← outer_location, show (outerFrame s).base = (stackRegion s).base + 400#64 from rfl, BitVec.add_assoc]
  rfl

private theorem fold_words (memory : Arm64.Memory) (base : Addr) (word : Nat → Addr) (n : Nat) :
    (List.range n).foldl (fun mem i => mem.write64 (base + BitVec.ofNat 64 (8 * i)) (word i)) memory =
      writeWords memory base word n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

private theorem saved_written (s : CPU) :
    writtenFrame s saved.zipIdx =
      writeWords s.mem (s.reg 2#5 + 16#64) (fun i => s.reg (saved[i]?.getD 0#5)) 13 := by
  have indices : saved.zipIdx = (List.range 13).map (fun i => (saved[i]?.getD 0#5, i)) := by decide +kernel
  unfold writtenFrame
  rw [indices, List.foldl_map]
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact fold_words _ _ _ _

private theorem transfer_memory (s : CPU) (target link : Addr) :
    ({s.put 1#5 link with pc := target} : CPU).mem = s.mem := rfl

private theorem first_arg_memory (s : CPU) : (firstState s).mem = s.mem := rfl

private theorem frame_memory (c : Invocation base) : (calledFirst c).mem = writtenFrame (reserved c.cpu) saved.zipIdx := by
  calc
    _ = (firstState (framed c.cpu)).mem := transfer_memory _ _ _
    _ = (framed c.cpu).mem := first_arg_memory _
    _ = _ := rfl

private theorem at_reserved (s : CPU) (r : Crypto.RISCV64.Reg) (different : r ≠ 2#5) :
    (reserved s).reg r = s.reg r := by
  change (s.put 2#5 (frameBase s)).reg r = _
  rw [reg_put, if_neg different]
  split
  · rename_i zero
    subst r
    exact (Crypto.RISCV64.reg_zero s).symm
  · rfl

private theorem first_saved (c : Invocation base) (i : Fin 13) :
    (calledFirst c).mem.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = c.cpu.reg (savedReg i) := by
  rw [frame_memory, saved_written, saved_address,
    show (reserved c.cpu).reg 2#5 = frameBase c.cpu by
      change (c.cpu.put 2#5 (frameBase c.cpu)).reg 2#5 = _
      simp [reg_put]]
  have actual := writeWords_word (reserved c.cpu).mem (frameBase c.cpu + 16#64)
    (fun n => (reserved c.cpu).reg (saved[n]?.getD 0#5)) 13 i.val i.isLt (by decide)
  exact actual.trans (at_reserved _ _ ((show ∀ j : Fin 13, savedReg j ≠ 2#5 by decide +kernel) i))

private theorem saved_exterior {upper : Bool} {actual : CPU} (g : ChildPoint c upper actual) (p : Addr)
    (held : (savedFrame c.cpu).Contains p) : ¬(childScope base actual).exclusive p := by
  intro owned
  rcases owned with output | stack
  · rw [g.output_region] at output
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by cases upper <;> decide : 400 + (if upper then 8 else 0) + 8 ≤ 416)
      (by decide : 416 + 104 ≤ 528) p ⟨output, held⟩
  · rw [g.stack_region] at stack
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide : 0 + 400 ≤ 416)
      (by decide : 416 + 104 ≤ 528) p ⟨stack, held⟩

private theorem saved_exterior_output (c : Invocation base) (p : Addr) (here : (savedFrame c.cpu).Contains p) :
    ¬(outputRegion c.cpu).Contains p := fun output =>
  c.stackOutput p ⟨regionSlice_inside _ _ _ c.stackValid (by decide : 416 + 104 ≤ 528) p here, output⟩

private theorem saved_word_same (c : Invocation base) (before after : Arm64.Memory)
    (held : ∀ p, (savedFrame c.cpu).Contains p → after.cells p = before.cells p) (i : Fin 13) :
    after.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      before.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
  apply read64_eq_of_cells
  intro j
  apply held
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ (regionSlice_valid _ _ _ c.stackValid (by decide : 416 + 104 ≤ 528))
  have hi := i.isLt
  have hj := j.isLt
  change 8 * i.val + j.val < 104
  omega

private theorem preserve_words (memoryA memoryB memoryC memoryD : Arm64.Memory) (area : Region)
    (first : ∀ p, area.Contains p → memoryB.cells p = memoryA.cells p)
    (second : ∀ p, area.Contains p → memoryC.cells p = memoryB.cells p)
    (third : ∀ p, area.Contains p → memoryD.cells p = memoryC.cells p) :
    ∀ p, area.Contains p → memoryD.cells p = memoryA.cells p := by
  intro p inside
  exact (third p inside).trans ((second p inside).trans (first p inside))

private theorem second_memory (c : Invocation base) (s : CPU) : (calledSecond c s).mem = s.mem := by
  calc
    _ = (secondState s).mem := transfer_memory _ _ _
    _ = _ := rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem final_saved {s t : CPU} {g : ChildPoint c false (calledFirst c)} {h : ChildPoint c true (calledSecond c s)}
    (a : ComponentResult g s) (b : ComponentResult h t)
    (facts : SelectFacts c t (selected t)) (i : Fin 13) :
    (selected t).mem.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = c.cpu.reg (savedReg i) := by
  have first p inside := a.frame p (saved_exterior g p inside)
  have second (p : Addr) (inside : (savedFrame c.cpu).Contains p) : t.mem.cells p = s.mem.cells p := by
    rw [← second_memory c s]
    exact b.frame p (saved_exterior h p inside)
  have third p inside := facts.exterior p (saved_exterior_output c p inside)
  have held := preserve_words (calledFirst c).mem s.mem t.mem (selected t).mem (savedFrame c.cpu) first second third
  exact (saved_word_same c _ _ held i).trans (first_saved c i)

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
