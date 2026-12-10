import Proofs.BlsG1InSubgroup.ARMWrapperScalarCall
import Proofs.BlsG1Mul.ARMStandardEntryMemory

namespace Crypto.BlsG1InSubgroup.ARM64
set_option maxRecDepth 4096

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1InSubgroup.Image

def fullStack (s : State) : Region := ⟨s.sp - 2384#64, 2384⟩
def workingStack (s : State) : Region := slice (fullStack s) 0 2288

theorem working_inside {s : State} (valid : (fullStack s).Valid) (a : Word)
    (here : (workingStack s).Contains a) : (fullStack s).Contains a :=
  slice_inside _ _ _ valid (by change 2288 ≤ 2384; decide) (by decide) a here

theorem working_valid {s : State} (valid : (fullStack s).Valid) : (workingStack s).Valid :=
  slice_valid _ _ _ valid (by change 2288 ≤ 2384; decide) (by decide)

theorem slice_working {s : State} (offset bytes : Nat) :
    slice (workingStack s) offset bytes = slice (fullStack s) offset bytes := by
  unfold workingStack slice
  simp only [BitVec.add_zero]

def savedStack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def originalPoint (s : State) : Region := pointRegion (s.readReg64 .x0)
def resultRegion (s : State) : Region := ⟨s.readReg64 .x1, 8⟩
def scalarLiteral (base : Word) : Region := ⟨base + BitVec.ofInt 64 arm64ScalarDelta, 32⟩
def betaLiteral (base : Word) : Region := ⟨base + BitVec.ofInt 64 arm64BetaDelta, 48⟩

theorem saved_slice (s : State) : savedStack s = slice (fullStack s) 2288 96 := by
  unfold savedStack slice fullStack
  congr 1
  generalize s.sp = address
  bv_decide

theorem saved_away {s : State} (valid : (fullStack s).Valid) :
    (workingStack s).Disjoint (savedStack s) := by
  rw [saved_slice]
  exact slices_disjoint _ _ _ _ _ valid (by decide) (by change 2384 ≤ 2384; decide) (by decide) (by decide)

theorem scalar_stack_slice {initial current : State} (placed : current.sp = initial.sp - 432#64) :
    BlsG1Mul.ARM64.Standard.outerStack current = slice (fullStack initial) 0 1952 := by
  unfold BlsG1Mul.ARM64.Standard.outerStack slice fullStack
  rw [placed]
  congr 1
  generalize initial.sp = address
  bv_decide

theorem scalar_stage_slice {initial current : State} (placed : current.sp = initial.sp - 432#64)
    (second : Bool) :
    pointRegion (current.sp + (if second then 144 else 0)) =
      slice (fullStack initial) (if second then 2096 else 1952) 144 := by
  unfold pointRegion slice fullStack
  rw [placed]
  cases second <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> congr 1 <;>
    generalize initial.sp = address <;> bv_decide

theorem scalar_placement {again : Bool} {base : Word} {initial localState entered : State}
    (position : localState.sp = initial.sp - 432#64)
    (entry : ScalarEntered again base localState entered) :
    BlsG1Mul.ARM64.Standard.outerStack entered = slice (fullStack initial) 0 1952 ∧
    BlsG1Mul.ARM64.Standard.entryOutput entered =
      slice (fullStack initial) (if again then 1952 else 2096) 144 ∧
    BlsG1Mul.ARM64.Standard.entryScalar entered = scalarLiteral base := by
  refine ⟨scalar_stack_slice (entry.sp.trans position), ?_, ?_⟩
  · unfold BlsG1Mul.ARM64.Standard.entryOutput
    rw [entry.dst]
    cases again
    · exact scalar_stage_slice position true
    · exact scalar_stage_slice position false
  · simp only [BlsG1Mul.ARM64.Standard.entryScalar, entry.scalar, scalarLiteral, arm64ScalarDelta]
    rfl

theorem scalar_stages_disjoint (s : State) (valid : (fullStack s).Valid) :
    (slice (fullStack s) 1952 144).Disjoint (slice (fullStack s) 2096 144) :=
  slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 2384; decide) (by decide) (by decide)

theorem scalar_stack_disjoint (s : State) (valid : (fullStack s).Valid) (second : Bool) :
    (slice (fullStack s) 0 1952).Disjoint (slice (fullStack s) (if second then 1952 else 2096) 144) := by
  cases second <;>
    exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 2384; decide) (by decide) (by decide)

end Crypto.BlsG1InSubgroup.ARM64
