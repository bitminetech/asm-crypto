import Proofs.P256PointLoad.X86Workspace
import Proofs.P256PointLoad.X86Leaf
import Proofs.Ed25519ScalarAdd.X86Access
import Proofs.ModularAdd.X86Access

namespace Crypto.P256.PointLoad.X86_64

open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open X86
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset disjoint_subsets)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.P256.PointLoad.ARM64 (Slot SlotOwner FieldOp plan)

set_option maxRecDepth 20000
set_option maxHeartbeats 11000000

private theorem slice_read {a : Crypto.Baseline.Authority} {r : Region} (outer : Readable a r)
    (first count : Nat) (fits : first + count ≤ r.bytes) : Readable a (regionSlice r first count) :=
  ⟨regionSlice_valid _ _ _ outer.valid fits, fun p inside => outer.grant p (regionSlice_inside _ _ _ outer.valid fits p inside)⟩

private theorem slice_write {a : Crypto.Baseline.Authority} {r : Region} (outer : Writable a r)
    (first count : Nat) (fits : first + count ≤ r.bytes) : Writable a (regionSlice r first count) :=
  ⟨regionSlice_valid _ _ _ outer.valid fits, fun p inside => outer.grant p (regionSlice_inside _ _ _ outer.valid fits p inside)⟩

theorem slot_read {base : Val} (c : Invocation base) (slot : Slot) :
    Readable c.authority ((workAt c.cpu).slot slot) := by
  have buffer : Readable c.authority ((workAt c.cpu).buffer slot.owner) := by
    cases slot.owner
    · exact slice_read c.readStack 56 128 (by change 56 + 128 ≤ 240; decide)
    · exact c.readOutput
  exact slice_read buffer _ _ ((work_valid c).fits slot)

theorem slot_write {base : Val} (c : Invocation base) (slot : Slot) :
    Writable c.authority ((workAt c.cpu).slot slot) := by
  have buffer : Writable c.authority ((workAt c.cpu).buffer slot.owner) := by
    cases slot.owner
    · exact slice_write c.writeStack 56 128 (by change 56 + 128 ≤ 240; decide)
    · exact c.writeOutput
  exact slice_write buffer _ _ ((work_valid c).fits slot)

private theorem operand_read {base : Val} (c : Invocation base) (operand : ARM64.Operand) :
    Readable c.authority ((workAt c.cpu).operand (tableAt base) operand) := by
  cases operand with
  | slot slot => exact slot_read c slot
  | encoding => exact slice_read c.readConstants 72 32 (by change 72 + 32 ≤ 304; decide)
  | curveCoefficient => exact slice_read c.readConstants 272 32 (by change 272 + 32 ≤ 304; decide)

structure ChildLayout {base : Val} (c : Invocation base) (i : Fin 9) (s : Cpu) : Prop where
  frame : Crypto.P256.ModMul.X86_64.stackRegion (reordered s) = childStack c.cpu
  scratch : Crypto.P256.ModMul.X86_64.scratchRegion (reordered s) = childScratch c.cpu
  link : Crypto.P256.ModMul.X86_64.linkRegion (reordered s) = childLink c.cpu
  result : Crypto.P256.ModMul.X86_64.resultRegion (reordered s) = (workAt c.cpu).slot (plan i).target
  left : Crypto.P256.ModMul.X86_64.leftRegion (reordered s) = (workAt c.cpu).operand (tableAt base) (plan i).lhs
  right : Crypto.P256.ModMul.X86_64.rightRegion (reordered s) = (workAt c.cpu).operand (tableAt base) (plan i).rhs
  table : Crypto.P256.ModMul.X86_64.tableRegion (reordered s) = fieldConstants base

theorem child_layout {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s)
    (i : Fin 9) (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (canonicalTarget : canonical (base + BitVec.ofNat 64 (targetOffset i)) = true) :
    ChildLayout c i (entered i s) := by
  have call := enter_call_effect i base s engine.running site canonicalTarget
  have args := plan_addresses i
  have dest := call.target.trans ((congrArg (argumentValue s) args.1).trans (slot_address engine _).symm)
  have lhs := call.left.trans ((congrArg (argumentValue s) args.2.1).trans (operand_address engine i site _ (.inl rfl)).symm)
  have rhs := call.right.trans ((congrArg (argumentValue s) args.2.2).trans (operand_address engine i site _ (.inr rfl)).symm)
  have link : (entered i s).regs.get .rsp = (childLink c.cpu).base := by
    rw [call.stack, engine.stack]
    change c.cpu.regs.get .rsp - 184#64 - 8#64 = c.cpu.regs.get .rsp - 240#64 + 48#64
    bv_omega
  have saved : Crypto.HMACSHA256.X86_64.savedBase (entered i s) = (childStack c.cpu).base := by
    rw [Crypto.HMACSHA256.X86_64.savedBase, link]
    change c.cpu.regs.get .rsp - 240#64 + 48#64 - 48#64 = c.cpu.regs.get .rsp - 240#64 + 0#64
    bv_omega
  have pool := call.constants.trans engine.pool
  refine ⟨congrArg (fun p => Region.mk p 56) saved, congrArg (fun p => Region.mk p 48) saved,
    congrArg (fun p => Region.mk p 8) link, congrArg (fun p => Region.mk p 32) dest, ?_, ?_, ?_⟩
  · exact (congrArg (fun p => Region.mk p 32) lhs).trans (WorkingMemory.operand_region _ _ _)
  · exact (congrArg (fun p => Region.mk p 32) rhs).trans (WorkingMemory.operand_region _ _ _)
  · simpa only [Crypto.P256.ModMul.X86_64.tableRegion, fieldConstants, regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      using congrArg (fun p => Region.mk p 40) pool

theorem ChildLayout.footprints {base : Val} {c : Invocation base} {i : Fin 9} {s : Cpu}
    (layout : ChildLayout c i s) : MulFootprints (reordered s) := by
  have work := work_valid c
  have constants := regionSlice_valid (tableAt base) 0 40 c.readConstants.valid (by change 40 ≤ 304; decide)
  have scratch := regionSlice_valid (stackAt c.cpu) 0 48 c.writeStack.valid (by change 48 ≤ 240; decide)
  have inside := regionSlice_subset (stackAt c.cpu) 0 48 0 56 c.writeStack.valid (by decide) (by decide)
    (by change 56 ≤ 240; decide)
  have apart (operand : ARM64.Operand) : (childStack c.cpu).Disjoint ((workAt c.cpu).operand (tableAt base) operand) :=
    work.operand_disjoint c.readConstants.valid rfl (child_locals_disjoint c) (child_point_disjoint c)
      (child_table_disjoint c) operand
  exact ⟨layout.frame ▸ child_valid c, layout.scratch ▸ scratch, layout.result ▸ work.slot _,
    layout.left ▸ work.operand c.readConstants.valid rfl _, layout.right ▸ work.operand c.readConstants.valid rfl _,
    layout.table ▸ constants, layout.frame ▸ layout.result ▸ apart (.slot (plan i).target),
    layout.scratch ▸ layout.left ▸ disjoint_subsets (apart (plan i).lhs) inside (fun _ h => h),
    layout.scratch ▸ layout.right ▸ disjoint_subsets (apart (plan i).rhs) inside (fun _ h => h),
    layout.scratch ▸ layout.table ▸ disjoint_subsets (child_table_disjoint c) inside
      (regionSlice_inside _ _ _ c.readConstants.valid (by change 40 ≤ 304; decide))⟩

theorem leaf_accesses (s : Cpu) (i : Instr) (form : Crypto.Ed25519.ScalarAdd.X86_64.LocalForm i) :
    Crypto.Kzg.FrMul.X86_64.dataAccesses s i = Crypto.Ed25519.ScalarAdd.X86_64.dataAccesses s i := by
  cases form with
  | scalar attached =>
    obtain ⟨op, len⟩ := i
    obtain ⟨shape, eq⟩ := attached
    change op = shape.op at eq
    subst op
    cases shape <;> rfl
  | select _ _ _ _ _ same => subst i; rfl
  | selectRegister _ _ _ _ same => subst i; rfl

private theorem lift_leaf_grants {a : Crypto.Baseline.Authority} {s : Cpu} {ops : List Instr}
    (checked : ops.all (fun i => Crypto.Ed25519.ScalarAdd.X86_64.operationChecked i.op) = true)
    (data : Crypto.Ed25519.ScalarAdd.X86_64.DataGrants a ops s) : Crypto.X86_64.LocalReplay.DataGrants a ops s := by
  induction ops generalizing s with
  | nil => exact trivial
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have kind := Crypto.Ed25519.ScalarAdd.X86_64.operation_checked checked.1
    obtain ⟨⟨events, seen, allowed⟩, tail⟩ := data
    exact ⟨⟨events, (leaf_accesses s i kind).trans seen, allowed⟩, ih checked.2 tail⟩

theorem ChildLayout.data {base : Val} {c : Invocation base} {i : Fin 9} {s : Cpu} (layout : ChildLayout c i s)
    (op : FieldOp) (running : s.ms = none)
    (inputs : op = .mul → Crypto.P256.ModMul.X86_64.InputValues (reordered s)) (live : (fieldRun op s).ms = none) :
    Crypto.X86_64.LocalReplay.DataGrants c.authority (fieldCode op) s := by
  have left : Readable c.authority (Crypto.P256.ModMul.X86_64.leftRegion (reordered s)) :=
    layout.left ▸ operand_read c (plan i).lhs
  have right : Readable c.authority (Crypto.P256.ModMul.X86_64.rightRegion (reordered s)) :=
    layout.right ▸ operand_read c (plan i).rhs
  have readDest : Readable c.authority (Crypto.P256.ModMul.X86_64.resultRegion (reordered s)) :=
    layout.result ▸ slot_read c (plan i).target
  have writeDest : Writable c.authority (Crypto.P256.ModMul.X86_64.resultRegion (reordered s)) :=
    layout.result ▸ slot_write c (plan i).target
  have table : Readable c.authority (Crypto.P256.ModMul.X86_64.tableRegion (reordered s)) :=
    layout.table ▸ slice_read c.readConstants 0 40 (by change 40 ≤ 304; decide)
  have link : Readable c.authority (Crypto.P256.ModMul.X86_64.linkRegion (reordered s)) :=
    layout.link ▸ slice_read c.readStack 48 8 (by change 48 + 8 ≤ 240; decide)
  have scratchRead : Readable c.authority (Crypto.P256.ModMul.X86_64.scratchRegion (reordered s)) :=
    layout.scratch ▸ slice_read c.readStack 0 48 (by change 48 ≤ 240; decide)
  have scratchWrite : Writable c.authority (Crypto.P256.ModMul.X86_64.scratchRegion (reordered s)) :=
    layout.scratch ▸ slice_write c.writeStack 0 48 (by change 48 ≤ 240; decide)
  let field : Crypto.Ed25519.ScalarAdd.X86_64.Windows c.authority s := ⟨
    fun off fits => permits_write writeDest off 8 fits,
    fun off fits => permits_read readDest off 8 fits, fun off fits => permits_read left off 8 fits,
    fun off fits => permits_read right off 8 fits, fun off fits => permits_read table off 8 (by change off + 8 ≤ 40; omega),
    fun off fits => permits_read link off 8 fits⟩
  cases op
  · have rights : Crypto.P256.ModMul.X86_64.CallGrants c.authority (reordered s) := ⟨
      permits_read left, permits_read right, permits_read table, permits_write writeDest,
      fun off fits => permits_read scratchRead off 8 fits, fun off fits => permits_write scratchWrite off 8 fits,
      by simpa only [Crypto.P256.ModMul.X86_64.linkRegion, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        permits_read link 0 8 (by change 8 ≤ 8; decide)⟩
    exact Crypto.Ed25519.ScalarMul.X86_64.reorderedGrants s c.authority running (inputs rfl) rights
  · exact lift_leaf_grants (by decide +kernel)
      (Crypto.Ed25519.ScalarAdd.X86_64.data_grants field Crypto.Ed25519.ScalarAdd.X86_64.operands_checked live)
  · exact lift_leaf_grants (by decide +kernel)
      (Crypto.Ed25519.ScalarAdd.X86_64.data_grants field (by decide +kernel) live)

end Crypto.P256.PointLoad.X86_64
