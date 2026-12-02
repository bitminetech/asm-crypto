import Proofs.AES128CTR.ARM64WrapperRegions
import Proofs.AES128CTR.ARM64ExpandRegions
import Proofs.AES128CTR.ARM64CtrRegions

namespace Crypto.AES128CTR.ARM64

open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned frame_base_end
  regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read caller_region_write
  caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20 (atByte)
open Crypto.Reference (AES128Key aes128CtrXor aes128Expand)
open EthLib.Cryptography.Aes (Block)

def wrapperStackRegion (s : Arm64.State) : Region := stackRegion s.sp 1424
def wrapperKeyRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 16⟩
def wrapperCounterRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 16⟩
def wrapperPayloadOffset (s : Arm64.State) : BitVec 64 := s.mem.read64 (s.readReg64 .x2 + 8#64)
def wrapperSource (s : Arm64.State) : Region :=
  ⟨s.readReg64 .x2 + wrapperPayloadOffset s, (inputCount s).toNat⟩
def wrapperTarget (s : Arm64.State) : Region := ⟨s.readReg64 .x3 + 24#64, (inputCount s).toNat⟩

structure WrapperSuccessRegions (s : Arm64.State) (inputExtent outputExtent : Nat) : Prop where
  available : 1424 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  inputValid : (wrapperInputRegion s inputExtent).Valid
  outputValid : (wrapperOutputRegion s outputExtent).Valid
  keyValid : (wrapperKeyRegion s).Valid
  counterValid : (wrapperCounterRegion s).Valid
  inputHeader : 24 ≤ (wrapperPayloadOffset s).toNat
  inputLength : (wrapperPayloadOffset s).toNat + (inputCount s).toNat ≤ inputExtent
  capacity : (outputCapacity s).toNat ≤ outputExtent
  stackInput : (wrapperStackRegion s).Disjoint (wrapperInputRegion s inputExtent)
  stackOutput : (wrapperStackRegion s).Disjoint (wrapperOutputRegion s outputExtent)
  stackKey : (wrapperStackRegion s).Disjoint (wrapperKeyRegion s)
  stackCounter : (wrapperStackRegion s).Disjoint (wrapperCounterRegion s)
  outputInput : (wrapperOutputRegion s outputExtent).Disjoint (wrapperInputRegion s inputExtent)
  outputCounter : (wrapperOutputRegion s outputExtent).Disjoint (wrapperCounterRegion s)
  outputKey : (wrapperOutputRegion s outputExtent).Disjoint (wrapperKeyRegion s)
  stackRead : ∀ p, (wrapperStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (wrapperStackRegion s).Contains p → s.mem.canWrite p 1 = true
  keyRead : ∀ p, (wrapperKeyRegion s).Contains p → s.mem.canRead p 1 = true
  counterRead : ∀ p, (wrapperCounterRegion s).Contains p → s.mem.canRead p 1 = true
  inputRead : ∀ p, (wrapperInputRegion s inputExtent).Contains p → s.mem.canRead p 1 = true
  outputRead : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → s.mem.canWrite p 1 = true

private def scheduleRegion (s : Arm64.State) := regionSlice (wrapperStackRegion s) 624 704
private def outputHeaderRegion (s : Arm64.State) (outputExtent : Nat) :=
  regionSlice (wrapperOutputRegion s outputExtent) 8 16

private theorem wrapper_stack_offset (s : Arm64.State) : wrapperStack s = s.sp - 800#64 := by
  unfold wrapperStack savedFrame
  rw [BitVec.sub_sub]
  rfl

private theorem wrapper_saved_slice (s : Arm64.State) :
    regionSlice (wrapperStackRegion s) 1328 96 = wrapperSavedRegion s :=
  stackRegion_slice _ 1424 1328 96 (by decide)

private theorem wrapper_schedule_base (s : Arm64.State) : (scheduleRegion s).base = wrapperStack s := by
  unfold scheduleRegion wrapperStackRegion
  rw [stackRegion_slice _ 1424 624 704 (by decide), wrapper_stack_offset]

theorem wrapper_entry_of_regions {s : Arm64.State} {m n : Nat} (r : WrapperSuccessRegions s m n)
    (header : 8 ≤ n) : WrapperEntryRegions s m n := by
  have inside : ∀ p, (wrapperSavedRegion s).Contains p → (wrapperStackRegion s).Contains p := by
    rw [← wrapper_saved_slice]
    exact regionSlice_inside _ _ _ (stackRegion_valid _ _ r.available) (by change 1328 + 96 ≤ 1424; decide)
  exact {
    available := by have := r.available; omega
    aligned := r.aligned
    inputValid := r.inputValid
    outputValid := r.outputValid
    inputHeader := by have := r.inputHeader; have := r.inputLength; omega
    outputHeader := header
    inputApart := disjoint_subsets r.stackInput inside (fun _ h => h)
    outputApart := disjoint_subsets r.stackOutput inside (fun _ h => h)
    inputRead := r.inputRead
    outputRead := r.outputRead
    stackRead := fun p h => r.stackRead p (inside p h)
    stackWrite := fun p h => r.stackWrite p (inside p h)
  }

private theorem wrapper_expand_regs (s : Arm64.State) (a : RejectionAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat) :
    (wrapperExpandSite s).sp = wrapperStack s ∧
    (wrapperExpandSite s).readReg64 .x0 = s.readReg64 .x0 ∧
    (wrapperExpandSite s).readReg64 .x1 = wrapperStack s := by
  obtain ⟨source, _, _, _, _, _, sp, _, _⟩ := ctr_accepted_entry_effect s a room
  obtain ⟨keyPtr, slots, _, _, _, callSP, _⟩ := expand_call_effect (ctrCapacityBranch s)
  exact ⟨callSP.trans sp, keyPtr.trans source, slots.trans sp⟩

private theorem wrapper_expand_regions {base : BitVec 64} {s : Arm64.State} {m n : Nat}
    (r : WrapperSuccessRegions s m n) (a : RejectionAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    {events : List InstructionObservation} (path : CtrNativeRun base s events (wrapperExpandSite s)) :
    ExpandCallRegions (wrapperExpandSite s) := by
  let called := wrapperExpandSite s
  obtain ⟨sp, src, dst⟩ := wrapper_expand_regs s a room
  have valid : (wrapperStackRegion s).Valid := stackRegion_valid _ _ r.available
  have stack : expandCallStackRegion called = regionSlice (wrapperStackRegion s) 0 624 := by
    unfold expandCallStackRegion wrapperStackRegion
    rw [sp, wrapper_stack_offset, stackRegion_slice _ 1424 0 624 (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  have output : expandDestinationRegion called = scheduleRegion s := by
    unfold expandDestinationRegion
    rw [dst, ← wrapper_schedule_base]
    rfl
  have key : expandCallKeyRegion called = wrapperKeyRegion s := by unfold expandCallKeyRegion wrapperKeyRegion; rw [src]
  have stackInside : ∀ p, (expandCallStackRegion called).Contains p → (wrapperStackRegion s).Contains p := by
    rw [stack]; exact regionSlice_inside _ 0 624 valid (by change _ ≤ 1424; decide)
  have outputInside : ∀ p, (scheduleRegion s).Contains p → (wrapperStackRegion s).Contains p :=
    regionSlice_inside _ 624 704 valid (by change _ ≤ 1424; decide)
  have endFrame := frame_base_end s.sp 800 (by have := r.available; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sp, wrapper_stack_offset]; have := r.available; omega
  · rw [sp, wrapper_stack_offset]; exact stackRegion_aligned _ 800 r.aligned (by decide) (by have := r.available; omega)
  · rw [key]; exact r.keyValid
  · rw [output]; exact regionSlice_valid _ 624 704 valid (by change _ ≤ 1424; decide)
  · rw [key]; exact disjoint_subsets r.stackKey stackInside (fun _ h => h)
  · rw [stack, output]; exact regionSlices_disjoint _ 0 624 624 704 valid (by decide) (by change _ ≤ 1424; decide)
  · exact fun p h => path.keeps_read p 1 (r.stackRead p (stackInside p h))
  · exact fun p h => (path.keeps_write p 1).trans (r.stackWrite p (stackInside p h))
  · rw [key]; exact fun p h => path.keeps_read p 1 (r.keyRead p h)
  · rw [output]; exact fun p h => path.keeps_read p 1 (r.stackRead p (outputInside p h))
  · rw [output]; exact fun p h => (path.keeps_write p 1).trans (r.stackWrite p (outputInside p h))

set_option maxRecDepth 8192 in
private theorem wrapper_calls_of_regions (base : BitVec 64) (s : Arm64.State) {m n : Nat} (r : WrapperSuccessRegions s m n)
    (key : AES128Key) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) :
    WrapperCallAccess s ∧
      CtrNativeRun base s (wrapperCapacityEvents s ++ wrapperExpandEvents s) (wrapperExpanded s) ∧
      (wrapperExpanded s).pc = CtrRoutine.wrapper.address base + 0x58#64 := by
  let expanded := wrapperExpanded s
  let headers := wrapperHeader s
  have a := rejection_access_of_regions (wrapper_entry_of_regions r (by have := r.capacity; omega))
  have guard := wrapper_capacity_observed base s a pc live code
  obtain ⟨setup, expandPC, link⟩ := wrapper_expand_start base s a room pc live (guard.keeps_code code)
  have front := guard.append setup
  have valid : (wrapperStackRegion s).Valid := stackRegion_valid _ _ r.available
  have saved : (wrapperSavedRegion s).Valid := stackRegion_valid _ _ (by have := r.available; omega)
  have outside (i : Fin 16) : 96 ≤ (atByte (s.readReg64 .x0) i.val - savedFrame s).toNat := by
    apply caller_outside_delta _ saved
    intro h
    have inside := regionSlice_inside _ 1328 96 valid (by change _ ≤ 1424; decide) _ (wrapper_saved_slice s ▸ h)
    exact r.stackKey _ ⟨inside, caller_region_contains_offset _ r.keyValid _ i.isLt⟩
  have keyBytes := wrapper_expand_bytes s key a room outside encoded
  have expansion := expand_call_access_of_regions base (wrapperExpandSite s) (wrapper_expand_regions r a room front)
    key keyBytes expandPC front.done_running (front.keeps_code code) (front.keeps_literals literals)
  have expandPath := expand_call_native_observed base _ key expansion keyBytes expandPC front.done_running (front.keeps_code code)
  have whole : CtrNativeRun base s (wrapperCapacityEvents s ++ wrapperExpandEvents s) expanded :=
    guard.append (setup.append expandPath)
  have finished := (expand_call_ref (wrapperExpandSite s) key expansion keyBytes).2.1.trans link
  obtain ⟨_, input, output, _, _⟩ := wrapper_expanded_registers s key a expansion room keyBytes
  have resultFits : 24 ≤ n := by have := r.capacity; omega
  have offsetWrite : expanded.mem.canWrite (headerBase expanded) 8 = true := by
    unfold headerBase
    rw [output]
    exact (whole.keeps_write _ 8).trans (caller_region_write _ _ r.outputValid r.outputWrite 8 8 (by change _ ≤ n; omega))
  have countWrite : expanded.mem.canWrite (headerBase expanded + 8#64) 8 = true := by
    unfold headerBase
    rw [output, BitVec.add_assoc]
    exact (whole.keeps_write _ 8).trans (caller_region_write _ _ r.outputValid r.outputWrite 16 8 resultFits)
  obtain ⟨_, _, status, _, _, headerInput, _, _⟩ := ctr_header_effect expanded offsetWrite countWrite
  have headerPath : CtrNativeRun base expanded _ headers :=
    native_observed_fragment (routine := .wrapper) wrapper_replay_bound.2.2.2.1 finished
      (whole.keeps_code code) (status.trans whole.done_running)
  have sourceRead : headers.mem.canRead (sourceOffsetAddr headers) 8 = true := by
    unfold sourceOffsetAddr
    rw [show headers.readReg64 .x21 = _ from headerInput.trans input]
    apply (whole.append headerPath).keeps_read
    exact caller_region_read _ _ r.inputValid r.inputRead 8 8 (by
      change _ ≤ m; have := r.inputHeader; have := r.inputLength; omega)
  refine ⟨⟨a, expansion, outside, offsetWrite, countWrite, sourceRead, ?_⟩, whole, finished⟩
  intro slot i j
  have offset : 64 * slot.val + 8 * i.val + j.val < 704 := by
    have := slot.isLt; have := i.isLt; have := j.isLt; omega
  have record := caller_region_contains_offset (scheduleRegion s)
    (regionSlice_valid _ 624 704 valid (by change _ ≤ 1424; decide)) _ offset
  have inStack := regionSlice_inside _ 624 704 valid (by change _ ≤ 1424; decide) _ record
  apply caller_outside_delta (outputHeaderRegion s n) (regionSlice_valid _ _ _ r.outputValid resultFits)
  intro hit
  apply r.stackOutput _ ⟨?_, regionSlice_inside _ _ _ r.outputValid resultFits _ hit⟩
  simpa only [atByte, planeAddress, wrapperSlot, BitVec.ofNat_add, BitVec.add_assoc, wrapper_schedule_base] using inStack

private def wrapperSetupRegion (s : Arm64.State) := regionSlice (wrapperStackRegion s) 0 1328

private theorem wrapper_saved_inside (s : Arm64.State) (valid : (wrapperStackRegion s).Valid) :
    ∀ p, (wrapperSavedRegion s).Contains p → (wrapperStackRegion s).Contains p := by
  rw [← wrapper_saved_slice]
  exact regionSlice_inside _ _ _ valid (by change _ ≤ 1424; decide)

private theorem wrapper_saved_byte (s : Arm64.State) (valid : (wrapperSavedRegion s).Valid) (i : Fin 12) (j : Fin 8) :
    (wrapperSavedRegion s).Contains (atByte (atByte (savedFrame s) (8 * i.val)) j.val) := by
  have inside := caller_region_contains_offset _ valid (8 * i.val + j.val) (by
    have := i.isLt; have := j.isLt; change _ < 96; omega)
  simpa only [wrapperSavedRegion, stackRegion, savedFrame, atByte, BitVec.ofNat_add, BitVec.add_assoc] using inside

private theorem wrapper_setup_inside (s : Arm64.State) (valid : (wrapperStackRegion s).Valid) :
    ∀ p, (wrapperSetupRegion s).Contains p → (wrapperStackRegion s).Contains p :=
  regionSlice_inside _ _ _ valid (by change _ ≤ 1424; decide)

private theorem wrapper_outside_calls (s : Arm64.State) {m n : Nat} (r : WrapperSuccessRegions s m n)
    (a : WrapperCallAccess s) (key : AES128Key) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (p : BitVec 64) (outside : ¬(wrapperSetupRegion s).Contains p)
    (header : ¬(outputHeaderRegion s n).Contains p) : OutsideWrapperCalls s p := by
  let called := wrapperExpandSite s
  obtain ⟨sp, _, dst⟩ := wrapper_expand_regs s a.entry room
  obtain ⟨_, localSp, _, _, _⟩ := expand_call_entry_effect called a.expand
  have valid : (wrapperStackRegion s).Valid := stackRegion_valid _ _ r.available
  have headerFits : 24 ≤ n := by have := r.capacity; omega
  have savedBase : savedFrame called = (regionSlice (wrapperStackRegion s) 528 96).base := by
    unfold savedFrame wrapperStackRegion
    rw [sp, wrapper_stack_offset, BitVec.sub_sub, stackRegion_slice _ 1424 528 96 (by decide)]
    rfl
  have workspace : expandWorkRegion (expandCallEntry called) = regionSlice (wrapperStackRegion s) 0 528 := by
    unfold expandWorkRegion sboxStack wrapperStackRegion
    rw [localSp, savedFrame, sp, wrapper_stack_offset, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub,
      stackRegion_slice _ 1424 0 528 (by decide)]
    rfl
  have keyBytes := wrapper_expand_bytes s key a.entry room a.keyOutsideSave encoded
  obtain ⟨_, _, output, _, _⟩ := wrapper_expanded_registers s key a.entry a.expand room keyBytes
  have headerBase' : headerBase (wrapperExpanded s) = (outputHeaderRegion s n).base := by
    unfold headerBase
    rw [output]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [savedBase]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ valid (by change 528 + 96 ≤ 1424; decide)) p
      (fun hit => outside (Crypto.HMACSHA256.regionSlice_subset _ 528 96 0 1328 valid (by decide) (by decide)
        (by change _ ≤ 1424; decide) p hit))
  · have validWork : (expandWorkRegion (expandCallEntry called)).Valid := by
      rw [workspace]; exact regionSlice_valid _ _ _ valid (by change 0 + 528 ≤ 1424; decide)
    apply outside_raw_expansion_of_workspace _ _ validWork
    rw [workspace]
    exact fun hit => outside (Crypto.HMACSHA256.regionSlice_subset _ 0 528 0 1328 valid (by decide) (by decide)
      (by change _ ≤ 1424; decide) p hit)
  · intro slot
    have slotted : expandCallSlot called slot = (regionSlice (wrapperSetupRegion s) (624 + 64 * slot.val) 64).base := by
      unfold expandCallSlot
      rw [dst, ← wrapper_schedule_base, BitVec.shiftLeft_eq_mul_twoPow]
      change (wrapperStackRegion s).base + 624#64 + BitVec.ofNat 64 slot.val * 64#64 = _
      rw [show 64#64 = BitVec.ofNat 64 64 by rfl, ← BitVec.ofNat_mul, Nat.mul_comm slot.val,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      change _ = (wrapperStackRegion s).base + 0#64 + BitVec.ofNat 64 (624 + 64 * slot.val)
      rw [BitVec.add_zero]
    have validSetup := regionSlice_valid _ 0 1328 valid (by change _ ≤ 1424; decide)
    have fits : 624 + 64 * slot.val + 64 ≤ (wrapperSetupRegion s).bytes := by
      have := slot.isLt; change _ ≤ 1328; omega
    rw [slotted]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ validSetup fits) p
      (fun hit => outside (regionSlice_inside _ _ _ validSetup fits p hit))
  · rw [headerBase']
    exact caller_outside_delta _ (regionSlice_valid _ _ _ r.outputValid headerFits) p header

private theorem wrapper_outside_saved (s : Arm64.State) {m n : Nat} (r : WrapperSuccessRegions s m n)
    (p : BitVec 64) (outside : ¬(wrapperStackRegion s).Contains p) : 96 ≤ (p - savedFrame s).toNat := by
  have valid : (wrapperSavedRegion s).Valid := stackRegion_valid _ _ (by have := r.available; omega)
  exact caller_outside_delta _ valid _ (fun hit =>
    outside (wrapper_saved_inside s (stackRegion_valid _ _ r.available) _ hit))

private theorem wrapper_offset_preserved (s : Arm64.State) {m n : Nat} (r : WrapperSuccessRegions s m n)
    (a : WrapperCallAccess s) (key : AES128Key) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) : WrapperOffsetPreserved s := by
  intro j
  let p := atByte (s.readReg64 .x2 + 8#64) j.val
  have valid : (wrapperStackRegion s).Valid := stackRegion_valid _ _ r.available
  have fits : 24 ≤ n := by have := r.capacity; omega
  have inputByte : (wrapperInputRegion s m).Contains p := by
    have inside := caller_region_contains_offset _ r.inputValid (8 + j.val) (by
      have := r.inputHeader; have := r.inputLength; have := j.isLt; change _ < m; omega)
    simpa only [p, wrapperInputRegion, atByte, BitVec.ofNat_add, BitVec.add_assoc] using inside
  have offStack : ¬(wrapperStackRegion s).Contains p := fun hit => r.stackInput _ ⟨hit, inputByte⟩
  exact ⟨wrapper_outside_saved s r p offStack,
    wrapper_outside_calls s r a key room encoded p (fun hit => offStack (wrapper_setup_inside s valid p hit))
      (fun hit => r.outputInput _ ⟨regionSlice_inside _ _ _ r.outputValid fits _ hit, inputByte⟩)⟩

private theorem wrapper_source_slice (s : Arm64.State) (m : Nat) :
    wrapperSource s = regionSlice (wrapperInputRegion s m) (wrapperPayloadOffset s).toNat (inputCount s).toNat := by
  unfold wrapperSource regionSlice wrapperInputRegion
  rw [BitVec.ofNat_toNat]
  congr 1

private theorem wrapper_target_slice (s : Arm64.State) (n : Nat) :
    wrapperTarget s = regionSlice (wrapperOutputRegion s n) 24 (inputCount s).toNat := rfl

private theorem wrapper_xor_args (s : Arm64.State) {m n : Nat} (r : WrapperSuccessRegions s m n)
    (a : WrapperCallAccess s) (key : AES128Key) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) :
    let call := wrapperXorSite s
    call.sp = wrapperStack s ∧ ctrXorKeyRegion call = scheduleRegion s ∧
      ctrXorCounterRegion call = wrapperCounterRegion s ∧ ctrXorSourceRegion call = wrapperSource s ∧
      ctrXorTargetRegion call = wrapperTarget s := by
  obtain ⟨slots, ctr, src, dst, count, _, sp, _, _, _⟩ := wrapper_call_effect s key a room encoded
  have srcOffset := wrapper_input_offset s key a room encoded (wrapper_offset_preserved s r a key room encoded)
  refine ⟨sp, ?_, ?_, ?_, ?_⟩
  · unfold ctrXorKeyRegion
    rw [slots, ← wrapper_schedule_base]
    rfl
  · unfold ctrXorCounterRegion wrapperCounterRegion; rw [ctr]
  · unfold ctrXorSourceRegion wrapperSource wrapperPayloadOffset; rw [src, count, srcOffset]
  · unfold ctrXorTargetRegion wrapperTarget; rw [dst, count]

private theorem wrapper_xor_stack (s : Arm64.State) (sp : (wrapperXorSite s).sp = wrapperStack s) :
    ctrXorStackRegion (wrapperXorSite s) = regionSlice (wrapperStackRegion s) 80 544 := by
  unfold ctrXorStackRegion wrapperStackRegion
  rw [sp, wrapper_stack_offset, stackRegion_slice _ 1424 80 544 (by decide)]
  unfold stackRegion
  rw [BitVec.sub_sub]
  rfl

private theorem wrapper_xor_regions {base : BitVec 64} {s : Arm64.State} {m n : Nat}
    (r : WrapperSuccessRegions s m n)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    {events : List InstructionObservation} (path : CtrNativeRun base s events (wrapperXorSite s))
    (sp : (wrapperXorSite s).sp = wrapperStack s)
    (keys : ctrXorKeyRegion (wrapperXorSite s) = scheduleRegion s)
    (counter : ctrXorCounterRegion (wrapperXorSite s) = wrapperCounterRegion s)
    (src : ctrXorSourceRegion (wrapperXorSite s) = wrapperSource s)
    (dst : ctrXorTargetRegion (wrapperXorSite s) = wrapperTarget s) :
    CtrXorRegions (wrapperXorSite s) := by
  let call := wrapperXorSite s
  have valid : (wrapperStackRegion s).Valid := stackRegion_valid _ _ r.available
  have stack := wrapper_xor_stack s sp
  have inside : ∀ p, (ctrXorStackRegion call).Contains p → (wrapperStackRegion s).Contains p := by
    rw [stack]; exact regionSlice_inside _ _ _ valid (by change _ ≤ 1424; decide)
  have sourceInside : ∀ p, (wrapperSource s).Contains p → (wrapperInputRegion s m).Contains p := by
    rw [wrapper_source_slice s m]; exact regionSlice_inside _ _ _ r.inputValid r.inputLength
  have targetFits : 24 + (inputCount s).toNat ≤ n := Nat.le_trans room r.capacity
  have targetInside : ∀ p, (wrapperTarget s).Contains p → (wrapperOutputRegion s n).Contains p := by
    rw [wrapper_target_slice s n]; exact regionSlice_inside _ _ _ r.outputValid targetFits
  have keysInside : ∀ p, (scheduleRegion s).Contains p → (wrapperStackRegion s).Contains p :=
    regionSlice_inside _ _ _ valid (by change _ ≤ 1424; decide)
  have endFrame := frame_base_end s.sp 800 (by have := r.available; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sp, wrapper_stack_offset]; have := r.available; omega
  · rw [sp, wrapper_stack_offset]; exact stackRegion_aligned _ 800 r.aligned (by decide) (by have := r.available; omega)
  · rw [counter]; exact r.counterValid
  · rw [src, wrapper_source_slice s m]; exact regionSlice_valid _ _ _ r.inputValid r.inputLength
  · rw [dst, wrapper_target_slice s n]; exact regionSlice_valid _ _ _ r.outputValid targetFits
  · rw [keys]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1424; decide)
  · rw [counter]; exact disjoint_subsets r.stackCounter inside (fun _ h => h)
  · rw [src]; exact disjoint_subsets r.stackInput inside sourceInside
  · rw [dst]; exact disjoint_subsets r.stackOutput inside targetInside
  · rw [stack, keys]; exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1424; decide)
  · rw [src, dst]
    exact fun p ⟨a, b⟩ => r.outputInput p ⟨targetInside p b, sourceInside p a⟩
  · rw [keys, dst]; exact disjoint_subsets r.stackOutput keysInside targetInside
  · exact fun p h => path.keeps_read p 1 (r.stackRead p (inside p h))
  · exact fun p h => (path.keeps_write p 1).trans (r.stackWrite p (inside p h))
  · rw [counter]; exact fun p h => path.keeps_read p 1 (r.counterRead p h)
  · rw [src]; exact fun p h => path.keeps_read p 1 (r.inputRead p (sourceInside p h))
  · rw [dst]; exact fun p h => (path.keeps_write p 1).trans (r.outputWrite p (targetInside p h))
  · rw [keys]; exact fun p h => path.keeps_read p 1 (r.stackRead p (keysInside p h))

theorem xor_outside_regions (call : Arm64.State) (p : BitVec 64)
    (access : CtrXorCallAccess call) (regions : CtrXorRegions call)
    (outsideStack : ¬(ctrXorStackRegion call).Contains p)
    (outsideTarget : ¬(ctrXorTargetRegion call).Contains p) :
    OutsideHelperWrites call p := by
  let start := ctrXorEntry call
  have valid : (ctrXorStackRegion call).Valid := stackRegion_valid _ _ regions.available
  have save : regionSlice (ctrXorStackRegion call) 448 96 = stackRegion call.sp 96 :=
    stackRegion_slice _ 544 448 96 (by decide)
  have sp : start.sp = call.sp - 160#64 := by
    rw [(ctr_xor_entry_effect call access.entry).2.2.2.2.2.2.2.1, savedFrame, BitVec.sub_sub]
    rfl
  have work : ctrLoopStackRegion start = regionSlice (ctrXorStackRegion call) 0 448 := by
    unfold ctrLoopStackRegion ctrXorStackRegion
    rw [sp, stackRegion_slice _ 544 0 448 (by decide), BitVec.sub_sub]
    rfl
  refine ⟨?_, ?_, caller_outside_delta _ regions.targetValid _ outsideTarget⟩
  · have available : 544 ≤ call.sp.toNat := regions.available
    have validSave : (stackRegion call.sp 96).Valid := stackRegion_valid _ _ (by omega)
    exact caller_outside_delta _ validSave _ (fun h =>
      outsideStack (regionSlice_inside _ _ _ valid (by change 448 + 96 ≤ 544; decide) _ (save ▸ h)))
  · have validWork : (ctrLoopStackRegion start).Valid := by
      rw [work]; exact regionSlice_valid _ _ _ valid (by change 0 + 448 ≤ 544; decide)
    apply outside_ctr_batch_of_region _ _ validWork
    rw [work]
    exact fun h => outsideStack (regionSlice_inside _ _ _ valid (by change 0 + 448 ≤ 544; decide) _ h)

def wrapperWritten (s : Arm64.State) : Region :=
  ⟨s.readReg64 .x3 + 8#64, 16 + (inputCount s).toNat⟩

private theorem outside_wrapper_written (s : Arm64.State) {n : Nat}
    (valid : (wrapperOutputRegion s n).Valid) (room : 24 + (inputCount s).toNat ≤ n) (p : BitVec 64)
    (outside : ¬(wrapperWritten s).Contains p) :
    ¬(outputHeaderRegion s n).Contains p ∧ ¬(wrapperTarget s).Contains p := by
  have combined : wrapperWritten s = regionSlice (wrapperOutputRegion s n) 8 (16 + (inputCount s).toNat) := rfl
  refine ⟨?_, ?_⟩
  · intro header
    apply outside
    rw [combined]
    exact Crypto.HMACSHA256.regionSlice_subset _ 8 16 8 (16 + (inputCount s).toNat) valid
      (by decide) (by omega) (by change _ ≤ n; omega) p header
  · intro target
    apply outside
    rw [combined]
    rw [wrapper_target_slice s n] at target
    exact Crypto.HMACSHA256.regionSlice_subset _ 24 (inputCount s).toNat 8 (16 + (inputCount s).toNat) valid
      (by decide) (by omega) (by change _ ≤ n; omega) p target

structure WrapperRegionAccess (s : Arm64.State) : Prop where
  success : WrapperSuccessAccess s
  headers : WrapperHeaderAccess s
  offset : WrapperOffsetPreserved s
  setupOutside : ∀ p, ¬(wrapperStackRegion s).Contains p → ¬(wrapperWritten s).Contains p →
    96 ≤ (p - savedFrame s).toNat ∧ OutsideWrapperCalls s p
  xorOutside : ∀ p, ¬(wrapperStackRegion s).Contains p → ¬(wrapperWritten s).Contains p →
    OutsideHelperWrites (wrapperXorSite s) p

set_option maxRecDepth 8192 in
theorem wrapper_success_access_of_regions (base : BitVec 64) (s : Arm64.State) {m n : Nat} (r : WrapperSuccessRegions s m n)
    (key : AES128Key) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : WrapperRegionAccess s := by
  let called := wrapperXorSite s
  obtain ⟨calls, setup, afterExpansion⟩ := wrapper_calls_of_regions base s r key room encoded pc live code literals
  obtain ⟨enter, invoke, _⟩ := wrapper_xor_start base s calls.offsetWrite calls.countWrite calls.sourceRead afterExpansion
    setup.done_running (setup.keeps_code code)
  have path := setup.append enter
  obtain ⟨sp, keys, counter, src, dst⟩ := wrapper_xor_args s r calls key room encoded
  have region := wrapper_xor_regions r room path sp keys counter src dst
  have access := ctr_xor_access_of_regions base called region invoke path.done_running (path.keeps_code code) (path.keeps_literals literals)
  have stack := wrapper_xor_stack s sp
  have valid : (wrapperStackRegion s).Valid := stackRegion_valid _ _ r.available
  have saveValid : (wrapperSavedRegion s).Valid := stackRegion_valid _ _ (by have := r.available; omega)
  have targetFits : 24 + (inputCount s).toNat ≤ n := Nat.le_trans room r.capacity
  have headerFits : 24 ≤ n := by omega
  have notHeaderOfOutside (p : BitVec 64) (off : ¬(wrapperOutputRegion s n).Contains p) :
      ¬(outputHeaderRegion s n).Contains p := fun h => off (regionSlice_inside _ _ _ r.outputValid headerFits p h)
  have notTargetOfOutside (p : BitVec 64) (off : ¬(wrapperOutputRegion s n).Contains p) :
      ¬(ctrXorTargetRegion called).Contains p := by
    rw [dst, wrapper_target_slice s n]
    exact fun h => off (regionSlice_inside _ _ _ r.outputValid targetFits p h)
  have xorOfOutside (p : BitVec 64) (off : ¬(wrapperStackRegion s).Contains p)
      (target : ¬(ctrXorTargetRegion called).Contains p) : OutsideHelperWrites called p := by
    apply xor_outside_regions called p access region _ target
    rw [stack]
    exact fun h => off (regionSlice_inside _ _ _ valid (by change 80 + 544 ≤ 1424; decide) p h)
  have savedSetup (i : Fin 12) (j : Fin 8) : OutsideWrapperCalls s (atByte (atByte (savedFrame s) (8 * i.val)) j.val) := by
    let p := atByte (atByte (savedFrame s) (8 * i.val)) j.val
    have saved := wrapper_saved_byte s saveValid i j
    have outside : ¬(wrapperOutputRegion s n).Contains p := fun h => r.stackOutput p
      ⟨wrapper_saved_inside s valid p saved, h⟩
    apply wrapper_outside_calls s r calls key room encoded p _ (notHeaderOfOutside p outside)
    intro hit
    exact regionSlices_disjoint _ 0 1328 1328 96 valid (by decide) (by change _ ≤ 1424; decide)
      p ⟨hit, wrapper_saved_slice s ▸ saved⟩
  have savedXor (i : Fin 12) (j : Fin 8) : OutsideHelperWrites called (atByte (atByte (savedFrame s) (8 * i.val)) j.val) := by
    let p := atByte (atByte (savedFrame s) (8 * i.val)) j.val
    have saved := wrapper_saved_byte s saveValid i j
    have outside : ¬(wrapperOutputRegion s n).Contains p := fun h => r.stackOutput p
      ⟨wrapper_saved_inside s valid p saved, h⟩
    apply xor_outside_regions called p access region _ (notTargetOfOutside p outside)
    rw [stack]
    intro hit
    exact regionSlices_disjoint _ 80 544 1328 96 valid (by decide) (by change _ ≤ 1424; decide)
      p ⟨hit, wrapper_saved_slice s ▸ saved⟩
  refine ⟨⟨calls, access, savedSetup, savedXor⟩, ⟨?_, ?_⟩, wrapper_offset_preserved s r calls key room encoded, ?_, ?_⟩
  · intro i
    let p := atByte (s.readReg64 .x3) i.val
    have inside : (wrapperOutputRegion s n).Contains p := caller_region_contains_offset _ r.outputValid i.val (by
      have := i.isLt; change _ < n; omega)
    have offStack : ¬(wrapperStackRegion s).Contains p := fun h => r.stackOutput p ⟨h, inside⟩
    have offHeader : ¬(outputHeaderRegion s n).Contains p := by
      intro hit
      exact regionSlices_disjoint _ 0 8 8 16 r.outputValid (by decide) headerFits p
        ⟨by simpa only [atByte, regionSlice, BitVec.add_zero] using
           caller_region_contains_offset (regionSlice (wrapperOutputRegion s n) 0 8)
             (regionSlice_valid _ _ _ r.outputValid (by change _ ≤ n; omega)) i.val i.isLt,
         hit⟩
    exact ⟨wrapper_outside_saved s r p offStack, wrapper_outside_calls s r calls key room encoded p
      (fun h => offStack (wrapper_setup_inside s valid p h)) offHeader⟩
  · intro i
    let p := atByte (s.readReg64 .x3) i.val
    have inside : (wrapperOutputRegion s n).Contains p := caller_region_contains_offset _ r.outputValid i.val (by
      have := i.isLt; change _ < n; omega)
    apply xorOfOutside p (fun h => r.stackOutput p ⟨h, inside⟩)
    rw [dst, wrapper_target_slice s n]
    intro hit
    exact regionSlices_disjoint _ 0 24 24 _ r.outputValid (by decide) targetFits p
      ⟨by simpa only [atByte, regionSlice, BitVec.add_zero] using
         caller_region_contains_offset (regionSlice (wrapperOutputRegion s n) 0 24)
           (regionSlice_valid _ _ _ r.outputValid (by change _ ≤ n; omega)) i.val i.isLt,
       hit⟩
  · intro p offStack offWritten
    exact ⟨wrapper_outside_saved s r p offStack, wrapper_outside_calls s r calls key room encoded p
      (fun h => offStack (wrapper_setup_inside s valid p h)) (outside_wrapper_written s r.outputValid targetFits p offWritten).1⟩
  · intro p offStack offWritten
    apply xorOfOutside p offStack
    rw [dst]
    exact (outside_wrapper_written s r.outputValid targetFits p offWritten).2

private theorem wrapper_input_of_regions (s : Arm64.State) {m n : Nat} (r : WrapperSuccessRegions s m n)
    (a : WrapperRegionAccess s) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (counter : Block) (input : ByteArray) (size : input.size = (inputCount s).toNat)
    (payload : ∀ i (within : i < input.size), s.mem.read8 (atByte (wrapperSource s).base i) = input[i].toBitVec)
    (block : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x1) i.val) = counter[i].toBitVec) :
    WrapperInput s counter input := by
  have targetFits : 24 + (inputCount s).toNat ≤ n := room.trans r.capacity
  have writtenInside (p : BitVec 64) (hit : (wrapperWritten s).Contains p) : (wrapperOutputRegion s n).Contains p :=
    regionSlice_inside _ 8 (16 + (inputCount s).toNat) r.outputValid (by change _ ≤ n; omega) p hit
  refine ⟨size, a.offset, ?_, ?_⟩
  · intro i within
    let p := atByte (wrapperSource s).base i
    have sourceValid : (wrapperSource s).Valid := by
      rw [wrapper_source_slice s m]
      exact regionSlice_valid _ _ _ r.inputValid r.inputLength
    have atSource : (wrapperSource s).Contains p := caller_region_contains_offset _ sourceValid i (by
      change i < (inputCount s).toNat; rwa [← size])
    have inside : (wrapperInputRegion s m).Contains p := by
      rw [wrapper_source_slice s m] at atSource
      exact regionSlice_inside _ _ _ r.inputValid r.inputLength p atSource
    exact ⟨payload i within, a.setupOutside p
      (fun hit => r.stackInput p ⟨hit, inside⟩) (fun hit => r.outputInput p ⟨writtenInside p hit, inside⟩)⟩
  · intro i
    let p := atByte (s.readReg64 .x1) i.val
    have inside : (wrapperCounterRegion s).Contains p := caller_region_contains_offset _ r.counterValid _ i.isLt
    exact ⟨block i, a.setupOutside p
      (fun hit => r.stackCounter p ⟨hit, inside⟩) (fun hit => r.outputCounter p ⟨writtenInside p hit, inside⟩)⟩

theorem wrapper_success_of_regions (base : BitVec 64) (s : Arm64.State) {m n : Nat} (r : WrapperSuccessRegions s m n)
    (key : AES128Key) (counter : Block) (input : ByteArray)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (size : input.size = (inputCount s).toNat)
    (payload : ∀ i (within : i < input.size), s.mem.read8 (atByte (wrapperSource s).base i) = input[i].toBitVec)
    (block : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x1) i.val) = counter[i].toBitVec)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    let out := executeCtrSuccess s
    let result := aes128CtrXor (aes128Expand key) counter input .full
    ∃ events : List InstructionObservation, ScopedReturn base scope s out events ∧ events = wrapperSuccessEvents s ∧
      events.length ≤ wrapperSuccessBudget (inputCount s).toNat ∧ out.readReg64 .x0 = 0#64 ∧
      out.mem.read64 (s.readReg64 .x3) = outputCapacity s ∧
      out.mem.read64 (s.readReg64 .x3 + 8#64) = 24#64 ∧
      out.mem.read64 (s.readReg64 .x3 + 16#64) = inputCount s ∧
      (∀ i (within : i < input.size), out.mem.read8 (atByte (wrapperTarget s).base i) =
        (result[i]'(by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec) ∧
      (∀ p, ¬(wrapperStackRegion s).Contains p → ¬(wrapperWritten s).Contains p → out.mem.cells p = s.mem.cells p) := by
  have a := wrapper_success_access_of_regions base s r key room encoded pc live code literals
  have inputBytes := wrapper_input_of_regions s r a room counter input size payload block
  have run := ctr_wrapper_success_observed base s key a.success room encoded pc live code
  obtain ⟨status, returns, stack, running, _, saved⟩ := ctr_success_registers s key a.success room encoded
  obtain ⟨capacity, offset, count⟩ := ctr_success_headers s key a.success a.headers room encoded
  refine ⟨wrapperSuccessEvents s, ⟨run, run.borrowed_accesses permissions, ⟨returns, stack, running.trans live, saved⟩⟩, rfl,
    wrapper_success_event_bound s key a.success room encoded, status, capacity, offset, count,
    ctr_success_payload_ref s key counter input a.success room encoded inputBytes, ?_⟩
  intro p offStack offWritten
  obtain ⟨outside, setup⟩ := a.setupOutside p offStack offWritten
  exact ctr_success_preserves_cell s key a.success room encoded p outside setup (a.xorOutside p offStack offWritten)

theorem wrapper_success_public_of_regions {base : BitVec 64} {s t : Arm64.State} {m n : Nat}
    (rS : WrapperSuccessRegions s m n) (rT : WrapperSuccessRegions t m n)
    (keyS keyT : AES128Key) (same : WrapperPublic s t) (pc : s.pc = CtrRoutine.wrapper.address base)
    (roomS : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encodedS : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = keyS[i].toBitVec)
    (encodedT : ∀ i : Fin 16, t.mem.read8 (atByte (t.readReg64 .x0) i.val) = keyT[i].toBitVec)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem)
    (literalsS : CtrLiteralsLoaded base s.mem) (literalsT : CtrLiteralsLoaded base t.mem) :
    wrapperSuccessEvents s = wrapperSuccessEvents t := by
  have roomT : 24 + (inputCount t).toNat ≤ (outputCapacity t).toNat := by
    rw [← same.count, ← same.capacity]; exact roomS
  have a := wrapper_success_access_of_regions base s rS keyS roomS encodedS pc liveS codeS literalsS
  have b := wrapper_success_access_of_regions base t rT keyT roomT encodedT (same.registers.pc.symm.trans pc) liveT codeT literalsT
  exact ctr_wrapper_success_public_trace keyS keyT same pc a.success b.success roomS roomT encodedS encodedT a.offset b.offset
    liveS liveT codeS codeT

end Crypto.AES128CTR.ARM64
