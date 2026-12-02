import Proofs.AES128CTR.ARM64CapacityTrace
import Proofs.AES128CTR.ARM64NativeConformance
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.AES128CTR.ARM64

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.ARM64.Imported (InstructionObservation caller_region_read caller_region_write
  caller_region_contains_offset caller_outside_delta)

def wrapperInputRegion (s : Arm64.State) (bytes : Nat) : Region := ⟨s.readReg64 .x2, bytes⟩
def wrapperOutputRegion (s : Arm64.State) (bytes : Nat) : Region := ⟨s.readReg64 .x3, bytes⟩
def wrapperSavedRegion (s : Arm64.State) : Region := stackRegion s.sp 96

structure WrapperEntryRegions (s : Arm64.State) (inputExtent outputExtent : Nat) : Prop where
  available : 800 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  inputValid : (wrapperInputRegion s inputExtent).Valid
  outputValid : (wrapperOutputRegion s outputExtent).Valid
  inputHeader : 24 ≤ inputExtent
  outputHeader : 8 ≤ outputExtent
  inputApart : (wrapperSavedRegion s).Disjoint (wrapperInputRegion s inputExtent)
  outputApart : (wrapperSavedRegion s).Disjoint (wrapperOutputRegion s outputExtent)
  inputRead : ∀ p, (wrapperInputRegion s inputExtent).Contains p → s.mem.canRead p 1 = true
  outputRead : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (wrapperSavedRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (wrapperSavedRegion s).Contains p → s.mem.canWrite p 1 = true

private theorem aligned_mask (p : BitVec 64) (h : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod p.toNat 4).trans h

theorem rejection_access_of_regions {s : Arm64.State} {inputExtent outputExtent : Nat}
    (r : WrapperEntryRegions s inputExtent outputExtent) : RejectionAccess s := by
  have room : 96 ≤ s.sp.toNat := by have := r.available; omega
  have valid : (wrapperSavedRegion s).Valid := stackRegion_valid _ _ room
  have saveAlign : (savedFrame s).toNat % 16 = 0 := stackRegion_aligned _ _ r.aligned (by decide) room
  have outside (p : BitVec 64) (h : ¬(wrapperSavedRegion s).Contains p) : 96 ≤ (p - savedFrame s).toNat :=
    caller_outside_delta _ valid p h
  refine ⟨?_, aligned_mask _ saveAlign, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (s.sp &&& 15#64 == 0#64) = true
    exact beq_iff_eq.mpr (aligned_mask _ r.aligned)
  · intro i
    exact caller_region_write s.mem _ valid r.stackWrite (8 * i.val) 8
      (by have := i.isLt; change _ ≤ 96; omega)
  · intro i
    exact caller_region_read s.mem _ valid r.stackRead (8 * i.val) 8
      (by have := i.isLt; change _ ≤ 96; omega)
  · exact caller_region_read s.mem _ r.inputValid r.inputRead 16 8 r.inputHeader
  · simpa only [wrapperOutputRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_read s.mem _ r.outputValid r.outputRead 0 8 r.outputHeader
  · intro i
    apply outside
    intro saved
    apply r.inputApart _ ⟨saved, ?_⟩
    have bounds : 16 + i.val < inputExtent := by have := i.isLt; have := r.inputHeader; omega
    simpa only [wrapperInputRegion, BitVec.ofNat_add, ← BitVec.add_assoc] using
      caller_region_contains_offset _ r.inputValid _ bounds
  · intro i
    apply outside
    intro saved
    apply r.outputApart _ ⟨saved, ?_⟩
    have bounds : i.val < outputExtent := by have := i.isLt; have := r.outputHeader; omega
    exact caller_region_contains_offset _ r.outputValid _ bounds

theorem wrapper_rejection_of_regions (base : BitVec 64) (s : Arm64.State)
    {inputExtent outputExtent : Nat} (r : WrapperEntryRegions s inputExtent outputExtent)
    (short : (outputCapacity s).toNat < 24 + (inputCount s).toNat)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    let out := rejectExecution s
    ∃ events : List InstructionObservation, ScopedReturn base scope s out events ∧ out.readReg64 .x0 = 1#64 ∧
      (∀ p, ¬(wrapperSavedRegion s).Contains p → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨events, run, status, frame⟩ :=
    ctr_wrapper_reject_native_ref base s (rejection_access_of_regions r) short pc live loaded permissions
  refine ⟨events, run, status, ?_⟩
  intro p outside
  have valid : (wrapperSavedRegion s).Valid := stackRegion_valid _ _ (by have := r.available; omega)
  exact frame p (caller_outside_delta _ valid p outside)

end Crypto.AES128CTR.ARM64
