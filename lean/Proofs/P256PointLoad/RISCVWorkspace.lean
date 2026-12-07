import Proofs.P256PointLoad.RISCVReturnPath
import Proofs.P256PointLoad.OtherWorkingMemory

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.PointLoad.ARM64 (Slot SlotOwner Operand plan)

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

def workAt (s : CPU) : WorkingMemory := ⟨regionSlice (stackAt s) 32 128, outputAt s⟩
def childScratch (s : CPU) : Region := regionSlice (stackAt s) 0 32
def fieldConstants (base : Addr) : Region := regionSlice (tableAt base) 0 40

theorem work_valid {base : Addr} (c : Invocation base) : (workAt c.cpu).Valid := by
  refine ⟨regionSlice_valid _ _ _ c.stackValid (by change 32 + 128 ≤ 272; decide),
    c.outputValid, rfl, rfl, ?_⟩
  exact disjoint_subsets c.stackOutput
    (regionSlice_inside _ _ _ c.stackValid (by change 32 + 128 ≤ 272; decide)) (fun _ h => h)

theorem child_valid {base : Addr} (c : Invocation base) : (childScratch c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by change 32 ≤ 272; decide)

theorem child_in_stack {base : Addr} (c : Invocation base) :
    ∀ p, (childScratch c.cpu).Contains p → (stackAt c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackValid (by change 32 ≤ 272; decide)

theorem child_locals_disjoint {base : Addr} (c : Invocation base) :
    (childScratch c.cpu).Disjoint (workAt c.cpu).locals :=
  regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 32 + 128 ≤ 272; decide)

theorem child_point_disjoint {base : Addr} (c : Invocation base) :
    (childScratch c.cpu).Disjoint (workAt c.cpu).point :=
  disjoint_subsets c.stackOutput (child_in_stack c) (fun _ h => h)

theorem child_table_disjoint {base : Addr} (c : Invocation base) :
    (childScratch c.cpu).Disjoint (tableAt base) :=
  fun p hit => c.separated p (.inr (child_in_stack c p hit.1)) (.inr (.inl hit.2))

theorem locals_base {base : Addr} {c : Invocation base} {s : CPU} (engine : Engine c s) :
    (workAt c.cpu).locals.base = s.reg 2 := by
  rw [engine.stack]
  change c.cpu.reg 2 - 272#64 + 32#64 = c.cpu.reg 2 - 240#64
  bv_omega

theorem slot_address {base : Addr} {c : Invocation base} {s : CPU} (engine : Engine c s) (slot : Slot) :
    ((workAt c.cpu).slot slot).base = argumentValue s (slotAddress slot) := by
  have stack : (stackAt c.cpu).base + 32#64 = s.reg 2 := locals_base engine
  cases slot <;> simp [WorkingMemory.slot, WorkingMemory.buffer, slotAddress, Slot.owner, Slot.offset,
    regionSlice, argumentValue, stack, ← engine.output, workAt]

private theorem coefficient_argument {base : Addr} {s : CPU} (i : Fin 9)
    (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (coefficient : (plan i).lhs = .curveCoefficient ∨ (plan i).rhs = .curveCoefficient) :
    argumentValue s .coefficient = ((workAt s).operand (tableAt base) .curveCoefficient).base := by
  have position : ∀ j : Fin 9,
      ((plan j).lhs = .curveCoefficient ∨ (plan j).rhs = .curveCoefficient) → argumentOffset j = 930 :=
    by decide +kernel
  rw [argumentValue, site, position i coefficient]
  simp only [WorkingMemory.operand, tableAt, regionSlice, BitVec.add_assoc]
  rfl

theorem operand_address {base : Addr} {c : Invocation base} {s : CPU} (engine : Engine c s)
    (i : Fin 9) (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) (operand : Operand)
    (selected : operand = (plan i).lhs ∨ operand = (plan i).rhs) :
    ((workAt c.cpu).operand (tableAt base) operand).base = argumentValue s (operandAddress operand) := by
  cases operand with
  | slot slot => exact slot_address engine slot
  | encoding =>
    change (tableAt base).base + 72#64 = s.reg 27 + 72#64
    rw [engine.pool]
  | curveCoefficient =>
    change _ = argumentValue s .coefficient
    exact (coefficient_argument i site (selected.elim (fun h => .inl h.symm) (fun h => .inr h.symm))).symm

end Crypto.P256.PointLoad.RISCV64
