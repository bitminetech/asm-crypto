import Proofs.BlsFpFromBytes64.ARMContext
import Proofs.BlsFpFromBytes64.ARMDispatch

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice disjoint_subsets)

inductive MulSite where
  | low
  | high

def MulSite.stage : MulSite → Stage
  | .low => .low
  | .high => .high

def MulSite.leftOffset : MulSite → Nat
  | .low => 32
  | .high => 80

def MulSite.targetOffset : MulSite → Nat
  | .low => 128
  | .high => 32

def MulSite.table : MulSite → Table
  | .low => .radixSquared
  | .high => .radixCubed

def MulSite.left (i : MulSite) (s : State) : Region := regionSlice (stack s) i.leftOffset 48
def MulSite.target (i : MulSite) (s : State) : Region := regionSlice (stack s) i.targetOffset 48

theorem mul_stack_base (s : State) : (mulStack s).base = s.sp - 272#64 := by
  rw [mulStack, stack, stackRegion_slice _ _ _ _ (by decide)]

theorem mul_stack_valid {base : Word} (c : Invocation base) : (mulStack c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by change _ ≤ 272; decide)

theorem mul_stack_inside {base : Word} (c : Invocation base) (p : Word) :
    (mulStack c.cpu).Contains p → (stack c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackValid (by change _ ≤ 272; decide) p

theorem mul_left_valid {base : Word} (c : Invocation base) (i : MulSite) : (i.left c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by change i.leftOffset + 48 ≤ 272; cases i <;> decide)

theorem mul_target_valid {base : Word} (c : Invocation base) (i : MulSite) : (i.target c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by change i.targetOffset + 48 ≤ 272; cases i <;> decide)

theorem mul_left_inside {base : Word} (c : Invocation base) (i : MulSite) (p : Word) :
    (i.left c.cpu).Contains p → (stack c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackValid (by change i.leftOffset + 48 ≤ 272; cases i <;> decide) p

theorem mul_target_inside {base : Word} (c : Invocation base) (i : MulSite) (p : Word) :
    (i.target c.cpu).Contains p → (stack c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackValid (by change i.targetOffset + 48 ≤ 272; cases i <;> decide) p

theorem mul_stack_left {base : Word} (c : Invocation base) (i : MulSite) :
    (mulStack c.cpu).Disjoint (i.left c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ c.stackValid
    (by change 32 ≤ i.leftOffset; cases i <;> decide)
    (by change i.leftOffset + 48 ≤ 272; cases i <;> decide)

theorem mul_stack_target {base : Word} (c : Invocation base) (i : MulSite) :
    (mulStack c.cpu).Disjoint (i.target c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ c.stackValid
    (by change 32 ≤ i.targetOffset; cases i <;> decide)
    (by change i.targetOffset + 48 ≤ 272; cases i <;> decide)

theorem mul_stack_table {base : Word} (c : Invocation base) (t : Table) :
    (mulStack c.cpu).Disjoint (tableRegion base t) :=
  disjoint_subsets (c.stackTable t) (mul_stack_inside c) (fun _ h => h)

theorem apart_from_disjoint {a b : Region} (aValid : a.Valid) (bValid : b.Valid) (apart : a.Disjoint b) :
    BlsFpMul.ARM64.apart a.base a.bytes b.base b.bytes := by
  intro i index
  apply caller_outside_delta _ aValid
  intro hit
  exact apart _ ⟨hit, caller_region_contains_offset _ bValid _ index⟩

theorem mul_left_address (i : MulSite) (s : State) :
    (i.left s).base = (low s).base + (if i matches .low then 0#64 else 48#64) := by
  cases i <;> simp [MulSite.left, MulSite.leftOffset, low, regionSlice, BitVec.add_assoc]

theorem mul_target_address (i : MulSite) (s : State) :
    (i.target s).base = (low s).base + (if i matches .low then 96#64 else 0#64) := by
  cases i <;> simp [MulSite.target, MulSite.targetOffset, low, regionSlice, BitVec.add_assoc]

end Crypto.BlsFpFromBytes64.ARM64
