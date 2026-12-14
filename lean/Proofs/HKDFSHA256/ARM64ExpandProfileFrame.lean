import Proofs.HKDFSHA256.ARM64ExpandCode
import Proofs.HMACSHA256.ARM64EntryProfileSerial

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.HMACSHA256.ARM64
  (Addr RoutineLocalSteps routineAddress programAt rangeEvents rangeSupported runRange
   routine_range_observes profileKeyFrame profileKeyFrameBytes finishSHALower)

def expandLower (fast : Bool) : Nat := finishSHALower fast + 224

def expandFrameBytes (fast : Bool) : Nat := expandLower fast + 192

def expandProfileFrame (fast : Bool) (s : Arm64.State) : Region := stackRegion s.sp (expandFrameBytes fast)

def expandLocalSP (s : Arm64.State) : Addr := s.sp - 192#64

def expandProfileKey (s : Arm64.State) : Region := ⟨expandLocalSP s + 96#64, 64⟩

def expandProfileDigest (s : Arm64.State) : Region := ⟨expandLocalSP s + 160#64, 32⟩

def expandProfileSpill (s : Arm64.State) : Region := ⟨expandLocalSP s, 96⟩

abbrev ProfileExpandLocal (base : Addr) := RoutineLocalSteps (expandProgram base)

theorem profile_expand_range {base : Addr} {off count : Nat} {s out : Arm64.State}
    (pc : s.pc = routineAddress base expand + BitVec.ofNat 64 off)
    (fits : off + 4 * count ≤ 2 ^ 64)
    (loaded : (expandProgram base).CodeLoaded s.mem)
    (supported : rangeSupported expand off count = true)
    (ran : runRange expand off count s = some out) (live : out.status = .Running) :
    ProfileExpandLocal base s (rangeEvents expand off count s) out ∧
      (rangeEvents expand off count s).length = count :=
  routine_range_observes pc fits loaded supported ran live

theorem expand_profile_sizes (fast : Bool) :
    expandFrameBytes fast = (if fast then 544 else 832) ∧
    expandLower fast - profileKeyFrameBytes fast = 128 := by
  cases fast <;> decide

theorem expand_frame_local_slice (fast : Bool) (s : Arm64.State) (off size : Nat) :
    regionSlice (expandProfileFrame fast s) (expandLower fast + off) size =
      ⟨expandLocalSP s + BitVec.ofNat 64 off, size⟩ := by
  simp only [expandProfileFrame, expandFrameBytes, expandLocalSP, stackRegion, regionSlice,
    BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (expandLower fast) = lower
  generalize BitVec.ofNat 64 off = offset
  have eq : s.sp - (lower + 192#64) + (lower + offset) = s.sp - 192#64 + offset := by
    rw [BitVec.add_comm lower 192#64, ← BitVec.sub_sub, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  rw [eq]

theorem expand_frame_key_workspace (fast : Bool) (s t : Arm64.State) (stack : t.sp = expandLocalSP s) :
    profileKeyFrame fast t =
      regionSlice (expandProfileFrame fast s) 128 (profileKeyFrameBytes fast) := by
  cases fast <;>
    simp [profileKeyFrame, expandProfileFrame, expandFrameBytes, expandLower, finishSHALower,
      profileKeyFrameBytes, stack, expandLocalSP, stackRegion, regionSlice, BitVec.sub_sub] <;> bv_decide

theorem expand_frame_finish_workspace (fast : Bool) (s t : Arm64.State) (stack : t.sp = expandLocalSP s) :
    stackRegion t.sp (expandLower fast) = regionSlice (expandProfileFrame fast s) 0 (expandLower fast) := by
  simp [stackRegion, stack, expandLocalSP, expandProfileFrame, expandFrameBytes, regionSlice,
    BitVec.sub_sub, BitVec.ofNat_add, BitVec.add_comm]

end Crypto.HKDFSHA256.ARM64
