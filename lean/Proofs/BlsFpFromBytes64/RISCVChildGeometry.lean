import Proofs.BlsFpFromBytes64.RISCVDispatch
import Proofs.BlsFpFromBytes64.RISCVInitial
import Proofs.BlsFpMul.RISCVFrame

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.Kzg.FrMul.RISCV64 (savedStack)

def childFrame (s : CPU) : Region := regionSlice (stack s) 0 80

def childLeft (s : CPU) : Stage → Region
  | .low => regionSlice (stack s) 80 48
  | .high => regionSlice (stack s) 128 48
  | .sum => regionSlice (stack s) 176 48

def childRight (base : Addr) (s : CPU) : Stage → Region
  | .low => tableRegion base .radixSquared
  | .high => tableRegion base .radixCubed
  | .sum => regionSlice (stack s) 80 48

def childOutput (s : CPU) : Stage → Region
  | .low => regionSlice (stack s) 176 48
  | .high => regionSlice (stack s) 80 48
  | .sum => output s

theorem child_frame_valid {base : Addr} (c : Invocation base) : (childFrame c.cpu).Valid :=
  regionSlice_valid _ 0 80 c.stackValid (by change _ ≤ 336; decide)

theorem child_frame_inside {base : Addr} (c : Invocation base) (p : Addr)
    (hit : (childFrame c.cpu).Contains p) : (stack c.cpu).Contains p :=
  regionSlice_inside _ 0 80 c.stackValid (by change _ ≤ 336; decide) p hit

theorem child_left_valid {base : Addr} (c : Invocation base) (i : Stage) :
    (childLeft c.cpu i).Valid := by
  cases i
  · exact regionSlice_valid _ 80 48 c.stackValid (by change _ ≤ 336; decide)
  · exact regionSlice_valid _ 128 48 c.stackValid (by change _ ≤ 336; decide)
  · exact regionSlice_valid _ 176 48 c.stackValid (by change _ ≤ 336; decide)

theorem child_output_valid {base : Addr} (c : Invocation base) (i : Stage) :
    (childOutput c.cpu i).Valid := by
  cases i
  · exact regionSlice_valid _ 176 48 c.stackValid (by change _ ≤ 336; decide)
  · exact regionSlice_valid _ 80 48 c.stackValid (by change _ ≤ 336; decide)
  · exact c.outputValid

theorem child_right_valid {base : Addr} (c : Invocation base) (i : Stage) :
    (childRight base c.cpu i).Valid := by
  cases i
  · exact c.tableValid .radixSquared
  · exact c.tableValid .radixCubed
  · exact regionSlice_valid _ 80 48 c.stackValid (by change _ ≤ 336; decide)

theorem child_frame_left {base : Addr} (c : Invocation base) (i : Stage) :
    (childFrame c.cpu).Disjoint (childLeft c.cpu i) := by
  cases i
  · exact regionSlices_disjoint _ 0 80 80 48 c.stackValid (by decide) (by change _ ≤ 336; decide)
  · exact regionSlices_disjoint _ 0 80 128 48 c.stackValid (by decide) (by change _ ≤ 336; decide)
  · exact regionSlices_disjoint _ 0 80 176 48 c.stackValid (by decide) (by change _ ≤ 336; decide)

theorem child_frame_right {base : Addr} (c : Invocation base) (i : Stage) :
    (childFrame c.cpu).Disjoint (childRight base c.cpu i) := by
  intro p h
  have inside := child_frame_inside c p h.1
  cases i
  · exact c.stackTable .radixSquared p ⟨inside, h.2⟩
  · exact c.stackTable .radixCubed p ⟨inside, h.2⟩
  · exact regionSlices_disjoint _ 0 80 80 48 c.stackValid (by decide) (by change _ ≤ 336; decide) p h

theorem child_frame_output {base : Addr} (c : Invocation base) (i : Stage) :
    (childFrame c.cpu).Disjoint (childOutput c.cpu i) := by
  cases i
  · exact regionSlices_disjoint _ 0 80 176 48 c.stackValid (by decide) (by change _ ≤ 336; decide)
  · exact regionSlices_disjoint _ 0 80 80 48 c.stackValid (by decide) (by change _ ≤ 336; decide)
  · exact fun p h => c.stackOutput p ⟨child_frame_inside c p h.1, h.2⟩

structure Pointers (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2 - 256#64
  destination : t.reg 9 = s.reg 10

theorem child_stack_exact {base : Addr} {s t u : CPU} {i : Stage}
    (fixed : Pointers s t) (call : Entered i base t u) :
    Crypto.Kzg.FrMul.RISCV64.stackRegion u = childFrame s := by
  unfold Crypto.Kzg.FrMul.RISCV64.stackRegion childFrame savedStack
  rw [stack, stackRegion_slice _ _ _ _ (by decide)]
  simp only [call.stack, fixed.stack, BitVec.sub_sub, BitVec.reduceAdd]

theorem child_pointers {base : Addr} {s t u : CPU} {i : Stage}
    (fixed : Pointers s t) (call : Entered i base t u) :
    u.reg 10 = (childOutput s i).base ∧
      u.reg 11 = (childLeft s i).base ∧
      u.reg 12 = (childRight base s i).base := by
  rw [call.output, call.left, call.right]
  have sp : t.reg 2#5 = s.reg 2#5 - 256#64 := fixed.stack
  have out : t.reg 9#5 = s.reg 10#5 := fixed.destination
  cases i <;>
    simp only [Stage.values, sp, out, childOutput, childLeft, childRight, output, stack,
      stackRegion_slice _ 336 80 48 (by decide), stackRegion_slice _ 336 128 48 (by decide),
      stackRegion_slice _ 336 176 48 (by decide), BitVec.sub_eq_add_neg, BitVec.add_assoc, Nat.reduceSub, BitVec.ofNat_eq_ofNat,
      BitVec.reduceNeg, BitVec.reduceAdd, true_and, and_true]

theorem child_left_size (s : CPU) (i : Stage) : (childLeft s i).bytes = 48 := by cases i <;> rfl
theorem child_right_size (base : Addr) (s : CPU) (i : Stage) : (childRight base s i).bytes = 48 := by cases i <;> rfl
theorem child_output_size (s : CPU) (i : Stage) : (childOutput s i).bytes = 48 := by cases i <;> rfl

end Crypto.BlsFpFromBytes64.RISCV64
