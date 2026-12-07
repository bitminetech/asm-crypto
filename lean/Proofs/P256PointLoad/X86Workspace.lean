import Proofs.P256PointLoad.X86ReturnPath
import Proofs.P256PointLoad.OtherWorkingMemory

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.PointLoad.ARM64 (Slot SlotOwner plan)

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

def workAt (s : Cpu) : WorkingMemory := ⟨regionSlice (stackAt s) 56 128, outputAt s⟩
def childStack (s : Cpu) : Region := regionSlice (stackAt s) 0 56
def childScratch (s : Cpu) : Region := regionSlice (stackAt s) 0 48
def childLink (s : Cpu) : Region := regionSlice (stackAt s) 48 8
def fieldConstants (base : Val) : Region := regionSlice (tableAt base) 0 40

theorem work_valid {base : Val} (c : Invocation base) : (workAt c.cpu).Valid := by
  refine ⟨regionSlice_valid _ _ _ c.writeStack.valid (by change 56 + 128 ≤ 240; decide),
    c.writeOutput.valid, rfl, rfl, ?_⟩
  exact disjoint_subsets c.stackOutput
    (regionSlice_inside _ _ _ c.writeStack.valid (by change 56 + 128 ≤ 240; decide)) (fun _ h => h)

theorem child_valid {base : Val} (c : Invocation base) : (childStack c.cpu).Valid :=
  regionSlice_valid _ _ _ c.writeStack.valid (by change 56 ≤ 240; decide)

theorem child_in_stack {base : Val} (c : Invocation base) :
    ∀ p, (childStack c.cpu).Contains p → (stackAt c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.writeStack.valid (by change 56 ≤ 240; decide)

theorem child_locals_disjoint {base : Val} (c : Invocation base) :
    (childStack c.cpu).Disjoint (workAt c.cpu).locals :=
  regionSlices_disjoint _ _ _ _ _ c.writeStack.valid (by decide) (by change 56 + 128 ≤ 240; decide)

theorem child_point_disjoint {base : Val} (c : Invocation base) :
    (childStack c.cpu).Disjoint (workAt c.cpu).point :=
  disjoint_subsets c.stackOutput (child_in_stack c) (fun _ h => h)

theorem child_table_disjoint {base : Val} (c : Invocation base) :
    (childStack c.cpu).Disjoint (tableAt base) :=
  fun p hit => c.separated p (.inr (child_in_stack c p hit.1)) (.inr (.inl hit.2))

theorem locals_base {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s) :
    (workAt c.cpu).locals.base = s.regs.get .rsp := by
  rw [engine.stack]
  change c.cpu.regs.get .rsp - 240#64 + 56#64 = c.cpu.regs.get .rsp - 184#64
  bv_omega

theorem slot_address {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s) (slot : Slot) :
    ((workAt c.cpu).slot slot).base = argumentValue s (slotAddress slot) := by
  cases slot <;> simp [WorkingMemory.slot, WorkingMemory.buffer, slotAddress, Slot.owner, Slot.offset,
    regionSlice, argumentValue, ← locals_base engine, engine.output, workAt]

private theorem coefficient_argument {base : Val} {s : Cpu} (i : Fin 9)
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (coefficient : (plan i).lhs = .curveCoefficient ∨ (plan i).rhs = .curveCoefficient) :
    argumentValue s .coefficient = ((workAt s).operand (tableAt base) .curveCoefficient).base := by
  have position : ∀ j : Fin 9,
      ((plan j).lhs = .curveCoefficient ∨ (plan j).rhs = .curveCoefficient) → argumentOffset j = 389 :=
    by decide +kernel
  rw [argumentValue, site, position i coefficient]
  simp only [WorkingMemory.operand, tableAt, regionSlice, BitVec.add_assoc]
  rfl

theorem operand_address {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s)
    (i : Fin 9) (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) (operand : ARM64.Operand)
    (selected : operand = (plan i).lhs ∨ operand = (plan i).rhs) :
    ((workAt c.cpu).operand (tableAt base) operand).base = argumentValue s (operandAddress operand) := by
  cases operand with
  | slot slot => exact slot_address engine slot
  | encoding =>
    change (tableAt base).base + 72#64 = s.regs.get .r15 + 72#64
    rw [engine.pool]
  | curveCoefficient =>
    change _ = argumentValue s .coefficient
    exact (coefficient_argument i site (selected.elim (fun h => .inl h.symm) (fun h => .inr h.symm))).symm

end Crypto.P256.PointLoad.X86_64
