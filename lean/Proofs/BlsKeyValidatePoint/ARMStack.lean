import Proofs.BlsKeyValidatePoint.ARMEntry
import Proofs.BlsG1Uncompress.ARMLocalMemory
import Proofs.BlsG1InSubgroup.ARMWrapperRegions

set_option maxRecDepth 14000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

def stack (s : State) : Region := ⟨s.sp - 2640#64, 2640⟩

def pointSlot (s : State) : Region := regionSlice (stack s) 2384 144

def flagSlot (s : State) : Region := regionSlice (stack s) 2528 8

def savedSlot (s : State) : Region := regionSlice (stack s) 2544 96

theorem stack_valid {s : State} (space : 2640 ≤ s.sp.toNat) : (stack s).Valid := by
  unfold stack Region.Valid
  rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using space)]
  change s.sp.toNat - 2640 + 2640 ≤ 2^64
  have bound := s.sp.isLt
  omega

theorem parser_stack {s t : State} (placed : t.sp = s.sp - 256#64) :
    BlsG1Uncompress.ARM64.frame t = regionSlice (stack s) 944 1440 := by
  unfold BlsG1Uncompress.ARM64.frame Crypto.HMACSHA256.stackRegion stack regionSlice
  rw [placed]
  congr 1
  bv_omega

theorem subgroup_stack {s t : State} (placed : t.sp = s.sp - 256#64) :
    BlsG1InSubgroup.ARM64.fullStack t = regionSlice (stack s) 0 2384 := by
  unfold BlsG1InSubgroup.ARM64.fullStack stack regionSlice
  rw [placed]
  congr 1
  bv_omega

theorem parser_output {s t : State} (placed : t.sp = s.sp - 256#64)
    (arg : t.readReg64 .x1 = t.sp) :
    BlsG1Uncompress.ARM64.output t = pointSlot s := by
  unfold BlsG1Uncompress.ARM64.output pointSlot stack regionSlice
  rw [arg, placed]
  congr 1
  bv_omega

theorem subgroup_point {s t : State} (placed : t.sp = s.sp - 256#64)
    (arg : t.readReg64 .x0 = t.sp) :
    BlsG1InSubgroup.ARM64.originalPoint t = pointSlot s := by
  unfold BlsG1InSubgroup.ARM64.originalPoint BlsG1Double.pointRegion pointSlot stack regionSlice
  rw [arg, placed]
  congr 1
  bv_omega

theorem subgroup_flag {s t : State} (placed : t.sp = s.sp - 256#64)
    (arg : t.readReg64 .x1 = t.sp + 144#64) :
    BlsG1InSubgroup.ARM64.resultRegion t = flagSlot s := by
  unfold BlsG1InSubgroup.ARM64.resultRegion flagSlot stack regionSlice
  rw [arg, placed]
  congr 1
  bv_omega

theorem saved_address (s : State) : (savedSlot s).base = s.sp - 96#64 := by
  unfold savedSlot stack regionSlice
  bv_omega

theorem parser_disjoint {s t : State} (valid : (stack s).Valid)
    (placed : t.sp = s.sp - 256#64) (arg : t.readReg64 .x1 = t.sp) :
    (BlsG1Uncompress.ARM64.frame t).Disjoint (BlsG1Uncompress.ARM64.output t) := by
  rw [parser_stack placed, parser_output placed arg]
  exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 2640; decide)

theorem subgroup_disjoint {s t : State} (valid : (stack s).Valid)
    (placed : t.sp = s.sp - 256#64)
    (first : t.readReg64 .x0 = t.sp) (second : t.readReg64 .x1 = t.sp + 144#64) :
    (BlsG1InSubgroup.ARM64.fullStack t).Disjoint (BlsG1InSubgroup.ARM64.originalPoint t) ∧
    (BlsG1InSubgroup.ARM64.fullStack t).Disjoint (BlsG1InSubgroup.ARM64.resultRegion t) ∧
    (BlsG1InSubgroup.ARM64.originalPoint t).Disjoint (BlsG1InSubgroup.ARM64.resultRegion t) := by
  rw [subgroup_stack placed, subgroup_point placed first, subgroup_flag placed second]
  exact ⟨regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 2640; decide),
    regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 2640; decide),
    regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 2640; decide)⟩

end Crypto.BlsKeyValidatePoint.ARM64
