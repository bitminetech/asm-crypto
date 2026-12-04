import Proofs.X25519.ARM64EntryCells
import Proofs.X25519.ARM64Epilogue

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlices_disjoint
  regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word writeWords_canRead savedRegister read64_eq_of_cells)

private theorem Caller.keeps_save {base : BitVec 64} (c : Caller base) {out : Arm64.State}
    (run : BodyRun base c.body out c.scalar c.coordinate) (p : BitVec 64)
    (onSave : (saves c.cpu).Contains p) : out.mem.cells p = (prologue c.cpu).mem.cells p := by
  have atStack := c.body_layout.1
  have baseAt := variable_base c.cpu
  change (stackAllocation c.cpu).base + BitVec.ofNat 64 224 = _ at baseAt
  have entry := entry_effect _ c.entry_grants
  have localFrame (off : Nat) (fit : off + 32 ≤ 512) :
      32 ≤ (p - ((prologue c.cpu).sp + BitVec.ofNat 64 off)).toNat := by
    have apart := regionSlices_disjoint (stackAllocation c.cpu) (224 + off) 32 736 96
      c.stack_valid (by omega) (by change 736 + 96 ≤ 832; decide)
    have slotValid := regionSlice_valid (stackAllocation c.cpu) (224 + off) 32 c.stack_valid (by change 224 + off + 32 ≤ 832; omega)
    have away := caller_outside_delta _ slotValid p (fun hit => apart p ⟨hit, onSave⟩)
    unfold regionSlice at away
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, baseAt,
      ← show (prologue c.cpu).sp = c.cpu.sp - 608#64 from c.start.stack] at away
    exact away
  have apartTemp : ¬ (slotRegion c.body.sp .temp).Contains p := by
    rw [atStack, variable_slot]
    exact fun hit => regionSlices_disjoint (stackAllocation c.cpu) (224 + Slot.temp.offset) 32 736 96
      c.stack_valid (by decide) (by change 736 + 96 ≤ 832; decide) p ⟨hit, onSave⟩
  have apartDeep : ¬ (stackRegion c.body.sp 224).Contains p := by
    rw [atStack, ← lower_stack]
    exact fun hit => regionSlices_disjoint (stackAllocation c.cpu) 0 224 736 96 c.stack_valid
      (by decide) (by change 736 + 96 ≤ 832; decide) p ⟨hit, onSave⟩
  have apartScratch : 64 ≤ (p - (c.body.sp - 64#64)).toNat := by
    have valid : (multiplyStack c.cpu).Valid := regionSlice_valid _ _ _ c.stack_valid (by decide : 160 + 64 ≤ 832)
    have away : ¬ (multiplyStack c.cpu).Contains p := by
      intro hit
      exact regionSlices_disjoint (stackAllocation c.cpu) 160 64 736 96
        c.stack_valid (by decide) (by change 736 + 96 ≤ 832; decide) p ⟨hit, onSave⟩
    have delta := caller_outside_delta _ valid p away
    rw [multiply_stack] at delta
    rw [atStack]
    exact delta
  have apartDest : 32 ≤ (p - c.body.readReg64 .x20).toNat := by
    rw [c.body_layout.2]
    exact caller_outside_delta _ c.outputExtent p
      (fun hit => c.stackOutput p ⟨regionSlice_inside _ 736 96 c.stack_valid (by change 736 + 96 ≤ 832; decide) _ onSave, hit⟩)
  have fields (slot : Slot) : 32 ≤ (p - (c.body.sp + BitVec.ofNat 64 slot.offset)).toNat := by
    rw [show c.body.sp = _ from entry.stack]
    exact localFrame slot.offset (by have := local_slot_fits slot; omega)
  exact (run.cells p fields apartScratch apartDeep apartTemp apartDest).trans
    (entry.keeps_cells p localFrame)

private theorem Caller.saved_address {base : BitVec 64} (c : Caller base) {out : Arm64.State}
    (run : BodyRun base c.body out c.scalar c.coordinate) :
    out.sp + 512#64 = (saves c.cpu).base := by
  rw [run.stack, c.body_layout.1, saved_base, BitVec.sub_eq_add_neg _ (608#64), BitVec.add_assoc]
  have delta : -608#64 + 512#64 = -96#64 := by decide +kernel
  rw [delta, ← BitVec.sub_eq_add_neg]

theorem Caller.saved_cells {base : BitVec 64} (c : Caller base) {out : Arm64.State}
    (run : BodyRun base c.body out c.scalar c.coordinate) (i : Fin 12) :
    CellsOnRange out.mem (prologue c.cpu).mem (out.sp + 512#64 + BitVec.ofNat 64 (8 * i.val)) 8 := by
  have valid : (saves c.cpu).Valid := regionSlice_valid _ _ _ c.stack_valid (by decide : 736 + 96 ≤ 832)
  intro j h
  rw [c.saved_address run, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.keeps_save run _ (caller_region_contains_offset _ valid (8 * i.val + j)
    (by change 8 * i.val + j < 96; have := i.isLt; omega))

theorem Caller.saved_word {base : BitVec 64} (c : Caller base) {out : Arm64.State}
    (run : BodyRun base c.body out c.scalar c.coordinate) (i : Fin 12) :
    out.mem.read64 (out.sp + 512#64 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  have cells := read64_eq_of_cells _ (fun j => c.saved_cells run i j.val j.isLt)
  rw [cells, c.saved_address run, saved_base, c.start.memory, frameMem]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem Caller.restore_alignment {base : BitVec 64} (c : Caller base) {out : Arm64.State}
    (run : BodyRun base c.body out c.scalar c.coordinate) :
    ((out.sp + 512#64) &&& 15#64 == 0#64) = true := by
  rw [c.saved_address run, saved_base, beq_iff_eq]
  exact Crypto.HMACSHA256.ARM64.stack_mask _
    (Crypto.HMACSHA256.stackRegion_aligned c.cpu.sp 96 c.stackAlignment (by decide) (by have := c.allocated; omega))

theorem Caller.restore_reads {base : BitVec 64} (c : Caller base) {out : Arm64.State}
    (run : BodyRun base c.body out c.scalar c.coordinate) :
    ∀ i : Fin 12, out.mem.canRead (out.sp + 512#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  have cells := c.saved_cells run i
  rw [canRead_cells_eq _ _ _ _ cells, c.start.memory, frameMem]
  apply writeWords_canRead
  have onStack := c.stack_read (736 + 8 * i.val) 8 (by have := i.isLt; omega)
  have address := saved_base c.cpu
  change (stackAllocation c.cpu).base + BitVec.ofNat 64 736 = c.cpu.sp - 96#64 at address
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, address] at onStack
  rw [c.saved_address run, saved_base]
  exact onStack

theorem Caller.leave {base : BitVec 64} (c : Caller base) {out : Arm64.State}
    (run : BodyRun base c.body out c.scalar c.coordinate) : EpilogueEffect out :=
  epilogue_effect out (c.restore_alignment run) (c.restore_reads run)

end Crypto.X25519.Ladder.ARM64
