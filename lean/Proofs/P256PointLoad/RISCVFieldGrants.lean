import Proofs.P256PointLoad.RISCVWorkspace
import Proofs.P256PointLoad.RISCVFieldEffect
import Proofs.P256ModMul.RISCVGrants
import Proofs.Ed25519ScalarMul.RISCV64Grants
import Proofs.Ed25519ScalarAdd.RISCVAccess
import Proofs.Secp256k1ModSub.RISCVAccess

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Ed25519.ScalarMul.RISCV64 (reordered reorder_effect reorder_memory nativeGrants)
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion_aligned)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.P256.PointLoad.ARM64 (Slot SlotOwner Operand FieldOp plan)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

private theorem stack_aligned {base : Addr} (c : Invocation base) :
    (stackAt c.cpu).base.toNat % 8 = 0 := by
  have aligned : (stackAt c.cpu).base.toNat % 16 = 0 :=
    stackRegion_aligned _ _ c.stackAligned (by decide) c.stackAvailable
  omega

private theorem slice_aligned (r : Region) (off : Nat) (baseAlign : r.base.toNat % 8 = 0)
    (offAlign : off % 8 = 0) : (regionSlice r off 32).base.toNat % 8 = 0 := by
  apply aligned_add _ _ baseAlign
  rw [BitVec.toNat_ofNat]
  omega

private theorem slot_aligned {base : Addr} (c : Invocation base) (slot : Slot) :
    ((workAt c.cpu).slot slot).base.toNat % 8 = 0 := by
  apply slice_aligned
  · cases slot.owner
    · exact slice_aligned (stackAt c.cpu) 32 (stack_aligned c) (by decide)
    · exact c.outputAligned
  · cases slot <;> decide

private theorem slot_in {base : Addr} (c : Invocation base) (slot : Slot) {p : Addr}
    (inside : ((workAt c.cpu).slot slot).Contains p) :
    (stackAt c.cpu).Contains p ∨ (outputAt c.cpu).Contains p := by
  have containing := (work_valid c).slot_inside slot p inside
  cases owner : slot.owner
  · exact .inl (regionSlice_inside _ _ _ c.stackValid (by change 32 + 128 ≤ 272; decide) p (by simpa only [owner] using containing))
  · rw [owner] at containing
    exact .inr containing

theorem read_slot {base : Addr} {c : Invocation base} {s : CPU} (geometry : SegmentState c s)
    (slot : Slot) (off : Nat) (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
    (Access.read (((workAt c.cpu).slot slot).base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  apply word_read ((work_valid c).slot slot) (slot_aligned c slot) _ off align fits
  intro p inside
  apply geometry.readable p 1
  rcases slot_in c slot inside with stack | out
  · exact c.readStack p stack
  · exact c.readOutput p out

private theorem write_word {base : Addr} {c : Invocation base} {s : CPU} (geometry : SegmentState c s)
    {r : Region} (valid : r.Valid) (baseAlign : r.base.toNat % 8 = 0)
    (grant : ∀ p, r.Contains p → c.cpu.mem.canWrite p 1 = true)
    (off : Nat) (align : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm geometry.permissions
    (fun p => p.w && !p.x) (r.base + BitVec.ofNat 64 off) 8
  have allowed := caller_region_write _ _ valid grant off 8 fits
  have address := slice_aligned r off baseAlign align
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨address, by simpa only [Arm64.Memory.canWrite, same] using allowed⟩

theorem write_slot {base : Addr} {c : Invocation base} {s : CPU} (geometry : SegmentState c s)
    (slot : Slot) (off : Nat) (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
    (Access.write (((workAt c.cpu).slot slot).base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  apply write_word geometry ((work_valid c).slot slot) (slot_aligned c slot) _ off align fits
  intro p inside
  rcases slot_in c slot inside with stack | out
  · exact c.writeStack p stack
  · exact c.writeOutput p out

theorem read_table {base : Addr} {c : Invocation base} {s : CPU} (geometry : SegmentState c s)
    (start length : Nat) (startAlign : start % 8 = 0) (extent : start + length ≤ 304)
    (off : Nat) (align : off % 8 = 0) (fits : off + 8 ≤ length) :
    (Access.read ((regionSlice (tableAt base) start length).base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  change (Access.read ((tableAt base).base + BitVec.ofNat 64 start + BitVec.ofNat 64 off) .double).permitted s.mem = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact word_read c.tableValid c.tableAligned
    (fun p h => geometry.readable p 1 (c.readConstants p h)) _ (by omega) (by change start + off + 8 ≤ 304; omega)

private theorem read_operand {base : Addr} {c : Invocation base} {s : CPU} (geometry : SegmentState c s)
    (operand : Operand) (off : Nat) (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
    (Access.read (((workAt c.cpu).operand (tableAt base) operand).base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  cases operand with
  | slot slot => exact read_slot geometry slot off align fits
  | encoding => exact read_table geometry 72 32 (by decide) (by decide) off align fits
  | curveCoefficient => exact read_table geometry 272 32 (by decide) (by decide) off align fits

structure ChildLayout {base : Addr} (c : Invocation base) (i : Fin 9) (s : CPU) : Prop where
  scratch : (⟨Crypto.P256.ModMul.RISCV64.savedStack s, 32⟩ : Region) = childScratch c.cpu
  result : (⟨s.reg 13, 32⟩ : Region) = (workAt c.cpu).slot (plan i).target
  left : (⟨s.reg 10, 32⟩ : Region) = (workAt c.cpu).operand (tableAt base) (plan i).lhs
  right : (⟨s.reg 11, 32⟩ : Region) = (workAt c.cpu).operand (tableAt base) (plan i).rhs
  table : (⟨s.reg 12, 40⟩ : Region) = fieldConstants base

theorem child_layout {base : Addr} {c : Invocation base} {s : CPU} (engine : Engine c s)
    (i : Fin 9) (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    ChildLayout c i (entered i s) := by
  have call := enter_call_effect i base s site
  have args := plan_addresses i
  have dest := call.target.trans ((congrArg (argumentValue s) args.1).trans (slot_address engine _).symm)
  have lhs := call.left.trans ((congrArg (argumentValue s) args.2.1).trans (operand_address engine i site _ (.inl rfl)).symm)
  have rhs := call.right.trans ((congrArg (argumentValue s) args.2.2).trans (operand_address engine i site _ (.inr rfl)).symm)
  have stack : Crypto.P256.ModMul.RISCV64.savedStack (entered i s) = (childScratch c.cpu).base := by
    change (entered i s).reg 2 - 32#64 = _
    rw [call.stack, engine.stack]
    change c.cpu.reg 2 - 240#64 - 32#64 = c.cpu.reg 2 - 272#64 + 0#64
    bv_omega
  have pool := call.constants.trans engine.pool
  refine ⟨congrArg (fun p => Region.mk p 32) stack, congrArg (fun p => Region.mk p 32) dest, ?_, ?_, ?_⟩
  · exact (congrArg (fun p => Region.mk p 32) lhs).trans (WorkingMemory.operand_region _ _ _)
  · exact (congrArg (fun p => Region.mk p 32) rhs).trans (WorkingMemory.operand_region _ _ _)
  · simpa only [fieldConstants, regionSlice,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero] using congrArg (fun p => Region.mk p 40) pool

theorem ChildLayout.footprints {base : Addr} {c : Invocation base} {i : Fin 9} {s : CPU}
    (layout : ChildLayout c i s) : Crypto.P256.ModMul.RISCV64.Footprints (reordered s) := by
  have work := work_valid c
  have constants := regionSlice_valid (tableAt base) 0 40 c.tableValid (by change 40 ≤ 304; decide)
  have forSlot (slot : Slot) : (childScratch c.cpu).Disjoint ((workAt c.cpu).slot slot) := by
    have buffer : (childScratch c.cpu).Disjoint ((workAt c.cpu).buffer slot.owner) := by
      cases slot.owner
      · exact child_locals_disjoint c
      · exact child_point_disjoint c
    exact disjoint_subsets buffer (fun _ h => h) (work.slot_inside slot)
  have scratchEq : Crypto.P256.ModMul.RISCV64.stackRegion (reordered s) = childScratch c.cpu := by
    simpa (config := {decide := true}) only [Crypto.P256.ModMul.RISCV64.stackRegion, Crypto.P256.ModMul.RISCV64.savedStack, reorder_effect] using layout.scratch
  have leftEq : Crypto.P256.ModMul.RISCV64.leftRegion (reordered s) = (workAt c.cpu).operand (tableAt base) (plan i).lhs := by
    simpa (config := {decide := true}) only [Crypto.P256.ModMul.RISCV64.leftRegion, Crypto.P256.ModMul.RISCV64.savedStack, reorder_effect] using layout.left
  have rightEq : Crypto.P256.ModMul.RISCV64.rightRegion (reordered s) = (workAt c.cpu).operand (tableAt base) (plan i).rhs := by
    simpa (config := {decide := true}) only [Crypto.P256.ModMul.RISCV64.rightRegion, Crypto.P256.ModMul.RISCV64.savedStack, reorder_effect] using layout.right
  have tableEq : Crypto.P256.ModMul.RISCV64.constantRegion (reordered s) = fieldConstants base := by
    simpa (config := {decide := true}) only [Crypto.P256.ModMul.RISCV64.constantRegion, Crypto.P256.ModMul.RISCV64.savedStack, reorder_effect] using layout.table
  have resultEq : Crypto.P256.ModMul.RISCV64.resultRegion (reordered s) = (workAt c.cpu).slot (plan i).target := by
    simpa (config := {decide := true}) only [Crypto.P256.ModMul.RISCV64.resultRegion, Crypto.P256.ModMul.RISCV64.savedStack, reorder_effect] using layout.result
  refine ⟨scratchEq ▸ child_valid c, resultEq ▸ work.slot _, ?_, ?_, tableEq ▸ constants,
    scratchEq ▸ resultEq ▸ forSlot _, ?_, ?_, ?_⟩
  · exact leftEq ▸ work.operand c.tableValid rfl _
  · exact rightEq ▸ work.operand c.tableValid rfl _
  · exact scratchEq ▸ leftEq ▸ work.operand_disjoint c.tableValid rfl
      (child_locals_disjoint c) (child_point_disjoint c) (child_table_disjoint c) _
  · exact scratchEq ▸ rightEq ▸ work.operand_disjoint c.tableValid rfl
      (child_locals_disjoint c) (child_point_disjoint c) (child_table_disjoint c) _
  · exact scratchEq ▸ tableEq ▸ disjoint_subsets (child_table_disjoint c) (fun _ h => h)
      (regionSlice_inside _ _ _ c.tableValid (by change 40 ≤ 304; decide))

theorem ChildLayout.data {base : Addr} {c : Invocation base} {i : Fin 9} {s : CPU}
    (layout : ChildLayout c i s) (geometry : SegmentState c s) (op : FieldOp) :
    Crypto.AES128CTR.RISCV64.DataGrants (fieldCode op) s := by
  have left (off : Nat) (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.read (s.reg 10 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [show s.reg 10 = _ from congrArg Region.base layout.left]
    exact read_operand geometry _ off align fits
  have right (off : Nat) (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.read (s.reg 11 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [show s.reg 11 = _ from congrArg Region.base layout.right]
    exact read_operand geometry _ off align fits
  have result (off : Nat) (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.write (s.reg 13 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [show s.reg 13 = _ from congrArg Region.base layout.result]
    exact write_slot geometry _ off align fits
  have table (off : Nat) (align : off % 8 = 0) (fits : off + 8 ≤ 40) :
      (Access.read (s.reg 12 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [show s.reg 12 = _ from congrArg Region.base layout.table]
    exact read_table geometry 0 40 (by decide) (by decide) off align fits
  have stackRead (off : Nat) (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.read (Crypto.P256.ModMul.RISCV64.savedStack s + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [show Crypto.P256.ModMul.RISCV64.savedStack s = _ from congrArg Region.base layout.scratch]
    exact word_read (child_valid c) (slice_aligned _ 0 (stack_aligned c) (by decide))
      (fun p h => geometry.readable p 1 (c.readStack p (child_in_stack c p h))) off align fits
  have stackWrite (off : Nat) (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.write (Crypto.P256.ModMul.RISCV64.savedStack s + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [show Crypto.P256.ModMul.RISCV64.savedStack s = _ from congrArg Region.base layout.scratch]
    exact write_word geometry (child_valid c) (slice_aligned _ 0 (stack_aligned c) (by decide))
      (fun p h => c.writeStack p (child_in_stack c p h)) off align fits
  let leaf : Crypto.Ed25519.ScalarAdd.RISCV64.CallGrants s :=
    ⟨left, right, fun off align fits => table off align (by omega), result⟩
  cases op
  · apply lift_grants
    apply nativeGrants
    constructor <;> simp only [Crypto.P256.ModMul.RISCV64.savedStack, reorder_memory, reorder_effect] <;>
      first | exact left | exact right | exact table | exact result | exact stackRead | exact stackWrite
  · exact Crypto.Ed25519.ScalarAdd.RISCV64.call_grants leaf
  · exact Crypto.Secp256k1.ModSub.RISCV64.call_grants leaf

end Crypto.P256.PointLoad.RISCV64
