import Proofs.BlsG2Compress.ARMFieldMemory
import Proofs.BlsG1Compress.ARMStandardFieldCalls

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

inductive Coefficient where
  | high | low

def Coefficient.child : Coefficient → Callee
  | .high => .toHigh
  | .low => .toLow

def Coefficient.inputOffset : Coefficient → Nat
  | .high => 1600
  | .low => 1552

def Coefficient.outputOffset : Coefficient → Nat
  | .high => 0
  | .low => 48

def Coefficient.source (i : Coefficient) (s : State) : Region :=
  regionSlice (frame s) i.inputOffset 48

def Coefficient.destination (i : Coefficient) (s : State) : Region :=
  regionSlice (output s) i.outputOffset 48

theorem Coefficient.target (i : Coefficient) (base : Address) :
    i.child.base base = Callee.toHigh.base base := by cases i <;> rfl

def bytesWork (origin : State) : Region := regionSlice (frame origin) 1232 320

theorem Coefficient.source_valid {base : Address} (c : Invocation base) (i : Coefficient) :
    (i.source c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by cases i <;> first | change 1600 + 48 ≤ 1856; decide | change 1552 + 48 ≤ 1856; decide)

theorem Coefficient.source_inside {base : Address} (c : Invocation base) (i : Coefficient)
    (p : Address) (h : (i.source c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by cases i <;> first | change 1600 + 48 ≤ 1856; decide | change 1552 + 48 ≤ 1856; decide) p h

theorem Coefficient.destination_valid {base : Address} (c : Invocation base) (i : Coefficient) :
    (i.destination c.cpu).Valid :=
  regionSlice_valid _ _ _ c.validOutput (by cases i <;> first | change 0 + 48 ≤ 96; decide | change 48 + 48 ≤ 96; decide)

theorem Coefficient.destination_inside {base : Address} (c : Invocation base) (i : Coefficient)
    (p : Address) (h : (i.destination c.cpu).Contains p) : (output c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.validOutput (by cases i <;> first | change 0 + 48 ≤ 96; decide | change 48 + 48 ≤ 96; decide) p h

theorem Coefficient.work_source {base : Address} (c : Invocation base) (i : Coefficient) :
    (bytesWork c.cpu).Disjoint (i.source c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by cases i <;> decide)
    (by cases i <;> first | change 1600 + 48 ≤ 1856; decide | change 1552 + 48 ≤ 1856; decide)

structure BytesGeometry (i : Coefficient) (origin entry : State) : Prop where
  source : Crypto.BlsFpToBytes.ARM64.StandardCall.inputRegion entry = i.source origin
  destination : Crypto.BlsFpToBytes.ARM64.StandardCall.outputRegion entry = i.destination origin
  stack : Crypto.BlsFpToBytes.ARM64.StandardCall.stackRegion entry = bytesWork origin

theorem bytes_geometry {base : Address} {origin s : State} (i : Coefficient)
    (here : Cursor base origin s (i.child.offset - 8)) :
    BytesGeometry i origin (entered i.child s) := by
  have call := entered_effect i.child base s here.pc
  constructor
  · change (⟨(entered i.child s).readReg64 .x0, 48⟩ : Region) = _
    rw [call.first]
    cases i
    · change (⟨s.sp + 48#64, 48⟩ : Region) = affineHigh origin
      rw [here.stack, affine_high_eq]
    · change (⟨s.sp, 48⟩ : Region) = affineLow origin
      rw [here.stack, affine_low_eq]
  · change (⟨(entered i.child s).readReg64 .x1, 48⟩ : Region) = _
    rw [call.second]
    cases i
    · change (⟨s.readReg64 .x20, 48⟩ : Region) = ⟨(output origin).base + 0#64, 48⟩
      rw [here.output, BitVec.add_zero]
    · change (⟨s.readReg64 .x20 + 48#64, 48⟩ : Region) = ⟨(output origin).base + 48#64, 48⟩
      rw [here.output]
  · change (⟨(entered i.child s).sp - 320#64, 320⟩ : Region) = _
    rw [call.stack, here.stack, BitVec.sub_sub, bytesWork, frame,
      Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl

end Crypto.BlsG2Compress.ARM64
