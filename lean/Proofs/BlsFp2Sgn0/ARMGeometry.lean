import Proofs.BlsFpCanonical.ARMStandardCall
import Proofs.BlsFp2Sgn0.ARMEntry
import Proofs.BlsFpCanonical.ARMCall
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)

def codeRegion (base : Word) : Region := ⟨base, 172⟩
def stackRegion (s : State) : Region := ⟨s.sp - 320#64, 320⟩
def inputRegion (s : State) : Region := ⟨s.readReg64 .x0, 96⟩
def outputRegion (s : State) : Region := ⟨s.readReg64 .x1, 8⟩
def childStack (s : State) := regionSlice (stackRegion s) 0 176
def scratch (s : State) := regionSlice (stackRegion s) 176 48
def savedFrame (s : State) := regionSlice (stackRegion s) 224 96
def coefficient (s : State) (upper : Bool) := regionSlice (inputRegion s) (if upper then 48 else 0) 48

theorem child_stack_geometry (initial child : State) (sp : child.sp = initial.sp - 144#64) :
    Crypto.BlsFpCanonical.ARM64.StandardCall.stackRegion child = childStack initial := by
  simp [Crypto.BlsFpCanonical.ARM64.StandardCall.stackRegion, childStack, regionSlice, stackRegion, sp, BitVec.sub_sub]

theorem scratch_address (s : State) : (scratch s).base = s.sp - 144#64 := by
  simp only [scratch, stackRegion, regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -(320#64) + 176#64 = -(144#64) by decide +kernel]

theorem saved_address (s : State) : (savedFrame s).base = s.sp - 96#64 := by
  simp only [savedFrame, stackRegion, regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -(320#64) + 224#64 = -(96#64) by decide +kernel]

theorem coefficient_address (s : State) (upper : Bool) : (coefficient s upper).base =
    s.readReg64 .x0 + (if upper then 48#64 else 0#64) := by
  cases upper <;> rfl

end Crypto.BlsFp2Sgn0.ARM64
