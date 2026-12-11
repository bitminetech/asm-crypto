import Proofs.BlsFpFromBytes64.X86Dispatch
import Proofs.BlsFpFromBytes64.X86Windows

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.BlsFpMul.X86_64.StandardCall (savedBase)

def childFrame (s : Cpu) : Region := regionSlice (stack s) 0 64

def childLeft (s : Cpu) : Stage → Region
  | .low => regionSlice (stack s) 64 48
  | .high => regionSlice (stack s) 112 48
  | .sum => regionSlice (stack s) 160 48

def childRight (base : Val) (s : Cpu) : Stage → Region
  | .low => tableRegion base .radixSquared
  | .high => tableRegion base .radixCubed
  | .sum => regionSlice (stack s) 64 48

def childOutput (s : Cpu) : Stage → Region
  | .low => regionSlice (stack s) 160 48
  | .high => regionSlice (stack s) 64 48
  | .sum => output s

theorem child_frame_valid {base : Val} (c : Invocation profile base) : (childFrame c.cpu).Valid :=
  regionSlice_valid _ 0 64 c.stackValid (by change _ ≤ 264; decide)

theorem child_frame_inside {base : Val} (c : Invocation profile base) (p : Val)
    (hit : (childFrame c.cpu).Contains p) : (stack c.cpu).Contains p :=
  regionSlice_inside _ 0 64 c.stackValid (by change _ ≤ 264; decide) p hit

theorem child_left_valid {base : Val} (c : Invocation profile base) (i : Stage) :
    (childLeft c.cpu i).Valid := by
  cases i
  · exact regionSlice_valid _ 64 48 c.stackValid (by change _ ≤ 264; decide)
  · exact regionSlice_valid _ 112 48 c.stackValid (by change _ ≤ 264; decide)
  · exact regionSlice_valid _ 160 48 c.stackValid (by change _ ≤ 264; decide)

theorem child_output_valid {base : Val} (c : Invocation profile base) (i : Stage) :
    (childOutput c.cpu i).Valid := by
  cases i
  · exact regionSlice_valid _ 160 48 c.stackValid (by change _ ≤ 264; decide)
  · exact regionSlice_valid _ 64 48 c.stackValid (by change _ ≤ 264; decide)
  · exact c.outputValid

theorem child_right_valid {base : Val} (c : Invocation profile base) (i : Stage) :
    (childRight base c.cpu i).Valid := by
  cases i
  · exact c.tableValid .radixSquared
  · exact c.tableValid .radixCubed
  · exact regionSlice_valid _ 64 48 c.stackValid (by change _ ≤ 264; decide)

theorem child_frame_left {base : Val} (c : Invocation profile base) (i : Stage) :
    (childFrame c.cpu).Disjoint (childLeft c.cpu i) := by
  cases i
  · exact regionSlices_disjoint _ 0 64 64 48 c.stackValid (by decide) (by change _ ≤ 264; decide)
  · exact regionSlices_disjoint _ 0 64 112 48 c.stackValid (by decide) (by change _ ≤ 264; decide)
  · exact regionSlices_disjoint _ 0 64 160 48 c.stackValid (by decide) (by change _ ≤ 264; decide)

theorem child_frame_right {base : Val} (c : Invocation profile base) (i : Stage) :
    (childFrame c.cpu).Disjoint (childRight base c.cpu i) := by
  intro p h
  have inside := child_frame_inside c p h.1
  cases i
  · exact c.stackTable .radixSquared p ⟨inside, h.2⟩
  · exact c.stackTable .radixCubed p ⟨inside, h.2⟩
  · exact regionSlices_disjoint _ 0 64 64 48 c.stackValid (by decide) (by change _ ≤ 264; decide) p h

theorem child_frame_output {base : Val} (c : Invocation profile base) (i : Stage) :
    (childFrame c.cpu).Disjoint (childOutput c.cpu i) := by
  cases i
  · exact regionSlices_disjoint _ 0 64 160 48 c.stackValid (by decide) (by change _ ≤ 264; decide)
  · exact regionSlices_disjoint _ 0 64 64 48 c.stackValid (by decide) (by change _ ≤ 264; decide)
  · exact fun p h => c.stackOutput p ⟨child_frame_inside c p h.1, h.2⟩

theorem child_stack_exact {base : Val} {s t u : Cpu} {i : Stage}
    (fixed : Pointers s t) (call : Entered i base t u) :
    Crypto.BlsFpMul.X86_64.StandardCall.stackRegion u = childFrame s := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.stackRegion childFrame savedBase
  rw [stack, stackRegion_slice _ _ _ _ (by decide)]
  simp only [call.rsp, fixed.stack, BitVec.sub_sub, BitVec.reduceAdd]

theorem child_pointers {base : Val} {s t u : Cpu} {i : Stage}
    (fixed : Pointers s t) (call : Entered i base t u) :
    u.regs.get .rdx = (childOutput s i).base ∧
      u.regs.get .rdi = (childLeft s i).base ∧
      u.regs.get .rsi = (childRight base s i).base := by
  rw [call.output, call.left, call.right]
  cases i <;>
    simp only [Stage.values, fixed.stack, fixed.destination, childOutput, childLeft, childRight, output, stack,
      stackRegion_slice _ 264 64 48 (by decide), stackRegion_slice _ 264 112 48 (by decide),
      stackRegion_slice _ 264 160 48 (by decide), BitVec.sub_eq_add_neg, BitVec.add_assoc, Nat.reduceSub, BitVec.ofNat_eq_ofNat,
      BitVec.reduceNeg, BitVec.reduceAdd, true_and, and_true]

theorem child_left_read {base : Val} (c : Invocation profile base) (i : Stage) :
    CanRead (childLeft c.cpu i) c.authority := by
  cases i
  · exact fun p hit => c.readStack p (regionSlice_inside _ 64 48 c.stackValid (by change _ ≤ 264; decide) p hit)
  · exact fun p hit => c.readStack p (regionSlice_inside _ 112 48 c.stackValid (by change _ ≤ 264; decide) p hit)
  · exact fun p hit => c.readStack p (regionSlice_inside _ 160 48 c.stackValid (by change _ ≤ 264; decide) p hit)

theorem child_right_read {base : Val} (c : Invocation profile base) (i : Stage) :
    CanRead (childRight base c.cpu i) c.authority := by
  cases i
  · exact c.readTable .radixSquared
  · exact c.readTable .radixCubed
  · exact fun p hit => c.readStack p (regionSlice_inside _ 64 48 c.stackValid (by change _ ≤ 264; decide) p hit)

theorem child_output_write {base : Val} (c : Invocation profile base) (i : Stage) :
    CanWrite (childOutput c.cpu i) c.authority := by
  cases i
  · exact fun p hit => c.writeStack p (regionSlice_inside _ 160 48 c.stackValid (by change _ ≤ 264; decide) p hit)
  · exact fun p hit => c.writeStack p (regionSlice_inside _ 64 48 c.stackValid (by change _ ≤ 264; decide) p hit)
  · exact c.writeOutput

theorem child_left_size (s : Cpu) (i : Stage) : (childLeft s i).bytes = 48 := by cases i <;> rfl
theorem child_right_size (base : Val) (s : Cpu) (i : Stage) : (childRight base s i).bytes = 48 := by cases i <;> rfl
theorem child_output_size (s : Cpu) (i : Stage) : (childOutput s i).bytes = 48 := by cases i <;> rfl

end Crypto.BlsFpFromBytes64.X86_64
