import Proofs.BlsPsi.ARMCoordinateSetup

namespace Crypto.BlsPsi.ARM64

open Crypto.Baseline
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

def coefficientOffset (y imaginary : Bool) : Nat := (if y then 96 else 0) + (if imaginary then 48 else 0)

def coefficientArea (s : Arm64.State) (y imaginary : Bool) : Region :=
  regionSlice (scratch s) (coefficientOffset y imaginary) 48

def temporaryReal (s : Arm64.State) : Region := regionSlice (scratch s) 192 48

def temporaryImaginary (s : Arm64.State) : Region := regionSlice (scratch s) 240 48

theorem coefficient_shape (s : Arm64.State) (y imaginary : Bool) :
    coefficientArea s y imaginary =
      ⟨s.sp-384#64+BitVec.ofNat 64 (coefficientOffset y imaginary),48⟩ := by
  rw [coefficientArea,scratch_shape]
  rfl

theorem real_shape (s : Arm64.State) : temporaryReal s = ⟨s.sp-384#64+192#64,48⟩ := by
  rw [temporaryReal,scratch_shape]
  rfl

theorem imaginary_shape (s : Arm64.State) : temporaryImaginary s = ⟨s.sp-384#64+240#64,48⟩ := by
  rw [temporaryImaginary,scratch_shape]
  rfl

theorem coefficient_valid {base : Address} (c : Invocation base) (y imaginary : Bool) :
    (coefficientArea c.cpu y imaginary).Valid :=
  regionSlice_valid _ _ _ (scratch_valid c) (by change coefficientOffset y imaginary + 48 ≤ 288; cases y <;> cases imaginary <;> decide +kernel)

theorem real_valid {base : Address} (c : Invocation base) : (temporaryReal c.cpu).Valid :=
  regionSlice_valid _ _ _ (scratch_valid c) (by change 192+48 ≤ 288; decide)

theorem imaginary_valid {base : Address} (c : Invocation base) : (temporaryImaginary c.cpu).Valid :=
  regionSlice_valid _ _ _ (scratch_valid c) (by change 240+48 ≤ 288; decide)

theorem coefficient_inside {base : Address} (c : Invocation base) (y imaginary : Bool) {p : Address} :
    (coefficientArea c.cpu y imaginary).Contains p → (scratch c.cpu).Contains p :=
  regionSlice_inside _ _ _ (scratch_valid c) (by change coefficientOffset y imaginary + 48 ≤ 288; cases y <;> cases imaginary <;> decide +kernel) p

theorem real_inside {base : Address} (c : Invocation base) {p : Address} :
    (temporaryReal c.cpu).Contains p → (scratch c.cpu).Contains p :=
  regionSlice_inside _ _ _ (scratch_valid c) (by change 192+48 ≤ 288; decide) p

theorem imaginary_inside {base : Address} (c : Invocation base) {p : Address} :
    (temporaryImaginary c.cpu).Contains p → (scratch c.cpu).Contains p :=
  regionSlice_inside _ _ _ (scratch_valid c) (by change 240+48 ≤ 288; decide) p

theorem real_disjoint {base : Address} (c : Invocation base) (y imaginary : Bool) :
    (coefficientArea c.cpu y imaginary).Disjoint (temporaryReal c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (scratch_valid c)
    (by change coefficientOffset y imaginary + 48 ≤ 192; cases y <;> cases imaginary <;> decide +kernel) (by change 192+48 ≤ 288; decide)

theorem imaginary_disjoint {base : Address} (c : Invocation base) (y imaginary : Bool) :
    (coefficientArea c.cpu y imaginary).Disjoint (temporaryImaginary c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (scratch_valid c)
    (by change coefficientOffset y imaginary + 48 ≤ 240; cases y <;> cases imaginary <;> decide +kernel) (by change 240+48 ≤ 288; decide)

theorem real_imaginary_disjoint {base : Address} (c : Invocation base) :
    (temporaryReal c.cpu).Disjoint (temporaryImaginary c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (scratch_valid c) (by change 192+48 ≤ 240; decide) (by change 240+48 ≤ 288; decide)

theorem operand_shape (s : Arm64.State) (y : Bool) :
    coefficientArea s y false = copiedRegion (s.sp-384#64+coordinateOffset y) 6 := by
  rw [coefficient_shape]
  cases y <;> rfl

theorem destination_shape (s : Arm64.State) :
    temporaryReal s = copiedRegion (s.sp-384#64+192#64) 6 := real_shape s

theorem imaginary_operand_shape (s : Arm64.State) (y : Bool) :
    coefficientArea s y true = Crypto.BlsFpNeg.ARM64.fieldRegion (s.sp-384#64+coordinateOffset y+48#64) := by
  rw [coefficient_shape,BitVec.add_assoc]
  cases y <;> rfl

end Crypto.BlsPsi.ARM64
