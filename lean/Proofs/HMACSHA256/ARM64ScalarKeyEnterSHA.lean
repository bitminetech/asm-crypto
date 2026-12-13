import Proofs.HMACSHA256.ARM64AcceleratedKeyAccess

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

private theorem scalar_guard_decode (os : System) :
    decodeRange (armKey os false) 0x2c 3 = decodeRange key 0x2c 3 := by
  cases os <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem scalar_key_prepare_long (os : System) (keyBase : Addr) (s : Arm64.State)
    (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : ProfileKeyCaller false os keyBase s input extent authority) (long : 64 < input.bytes.size) :
    ∃ tested events,
      RoutineLocalSteps (programAt (armKey os false) keyBase) s events tested ∧
      events.length = 14 ∧ events = acceleratedKeyLongPrefix keyBase s ∧ tested.pc = keyBase + 0x74#64 ∧
      (programAt (armKey os false) keyBase).CodeLoaded tested.mem ∧
      tested.sp = s.sp - 96#64 ∧ tested.readReg64 .x0 = s.readReg64 .x0 ∧
      tested.readReg64 .x1 = s.readReg64 .x1 ∧
      CallerEntry (relocatedKeyTarget os false keyBase)
        (relocatedKeyCall os false keyBase tested) input extent ∧
      (∀ i : Fin 64, tested.mem.read8 (tested.readReg64 .x1 + BitVec.ofNat 64 i.val) = 0#8) ∧
      (∀ i : Fin 64,
        416 ≤ (tested.readReg64 .x1 + BitVec.ofNat 64 i.val -
          entryStack (relocatedKeyCall os false keyBase tested)).toNat) ∧
      GrantsPreserved s.mem tested.mem ∧ keyPlatform tested = keyPlatform s ∧
      (∀ i : Fin 96, tested.mem.cells (tested.sp + BitVec.ofNat 64 i.val) =
        (enteredState s 96#64).mem.cells (tested.sp + BitVec.ofNat 64 i.val)) ∧
      (∀ p, ¬ (profileKeyFrame false s).Contains p → ¬ (keyOutput s).Contains p →
        tested.mem.cells p = s.mem.cells p) := by
  obtain ⟨cleared, _, initial, initialLength, initialTrace, ready⟩ := profile_key_clear false os keyBase s input extent authority caller
  let work := profileKeyFrame false s
  let nested := regionSlice work 0 416
  let tested := keyTestState cleared (BitVec.ofNat 64 input.bytes.size)
  let callee := relocatedKeyCall os false keyBase tested
  have workValid : work.Valid := stackRegion_valid _ _ caller.available
  have nestedFits : 0 + 416 ≤ work.bytes := by change 416 ≤ 512; decide
  have nestedValid : nested.Valid := regionSlice_valid _ _ _ workValid nestedFits
  have inNested (p : Addr) (hit : nested.Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ workValid nestedFits p hit
  have low : 96 ≤ s.sp.toNat := by have available : 512 ≤ s.sp.toNat := caller.available; omega
  have frameAligned : (s.sp - 96#64).toNat % 16 = 0 :=
    stackRegion_aligned _ 96 caller.aligned (by decide) low
  have header : 24 ≤ extent := by
    have := caller.layout.1
    have := caller.layout.2.2.1
    have := caller.fits
    omega
  have countReadable : cleared.mem.canRead (cleared.readReg64 .x0 + 16#64) 8 = true := by
    rw [ready.source]
    exact ready.grants.read _ _ (caller_region_read _ _ caller.inputValid
      (fun p h => (caller.inputRead p h).2) 16 8 header)
  have compare : runRange (armKey os false) 0x2c 3 cleared = some tested := by
    simpa only [runRange, scalar_guard_decode] using
      key_length_test cleared (BitVec.ofNat 64 input.bytes.size) ready.encoding.count countReadable
  have guardSupported : rangeSupported (armKey os false) 0x2c 3 = true := by cases os <;> decide +kernel
  obtain ⟨test, testLength⟩ := routine_range_observes ready.pc (by decide) (ready.loaded)
    guardSupported compare (show tested.status = .Running from ready.live)
  have beforeCall := initial.append test
  have grants := ready.grants.trans (run_range_grants guardSupported compare)
  have branch : tested.pc = keyBase + 0x74#64 := by
    change (if 64 < (BitVec.ofNat 64 input.bytes.size).toNat then cleared.pc + 72#64
      else cleared.pc + 12#64) = _
    have := caller.lengthBound
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos long, ready.pc, BitVec.add_assoc]
    rfl
  have testedIn : tested.readReg64 .x0 = s.readReg64 .x0 := by
    simp (config := {decide := true}) [tested, keyTestState, reg_write_gpr, Arm64.Reg.x0,
      Arm64.Reg.x2, ready.source]
  have testedOut : tested.readReg64 .x1 = s.readReg64 .x1 := by
    simp (config := {decide := true}) [tested, keyTestState, reg_write_gpr, Arm64.Reg.x1,
      Arm64.Reg.x2, ready.dest]
  have calleeIn : callee.readReg64 .x0 = s.readReg64 .x0 := by
    simpa (config := {decide := true}) [callee, relocatedKeyCall, reg_write_gpr, Arm64.Reg.lr,
      Arm64.Reg.x0] using testedIn
  have calleeOut : callee.readReg64 .x1 = s.readReg64 .x1 := by
    simpa (config := {decide := true}) [callee, relocatedKeyCall, reg_write_gpr, Arm64.Reg.lr,
      Arm64.Reg.x1] using testedOut
  let target := relocatedKeyTarget os false keyBase
  have stk : callerStack callee = nested := by
    change (⟨cleared.sp - 416#64, 416⟩ : Region) = _
    rw [ready.stack, BitVec.sub_sub]
    exact (stackRegion_slice _ 512 0 416 (by decide)).symm
  have src : callerInput callee extent = keyInput s extent := by
    change (⟨callee.readReg64 .x0, extent⟩ : Region) = _
    rw [calleeIn]
    rfl
  have dst : callerOutput callee = regionSlice (keyOutput s) 0 32 := by
    change (⟨callee.readReg64 .x1, 32⟩ : Region) = _
    simp [calleeOut, regionSlice, keyOutput]
  have image : callerImage target = profileSHAText false os keyBase := rfl
  have outFits : 0 + 32 ≤ (keyOutput s).bytes := by change 32 ≤ 64; decide
  have outputInside (p : Addr) (hit : (callerOutput callee).Contains p) : (keyOutput s).Contains p :=
    regionSlice_inside _ 0 32 caller.outputValid outFits p (dst ▸ hit)
  have resources : ShaResources target callee extent := {
    loaded := beforeCall.keeps_code caller.shaLoaded
    messageAligned := calleeIn.symm ▸ caller.inputAligned
    digestAligned := calleeOut.symm ▸ caller.outputAligned
    stackAligned := by change cleared.sp.toNat % 16 = 0; rw [ready.stack]; exact frameAligned
    stackAvailable := by
      change 416 ≤ cleared.sp.toNat
      rw [ready.stack]
      have heavy : 512 ≤ s.sp.toNat := caller.available
      have sp := frame_base_end s.sp 96 low
      change (s.sp - 96#64).toNat + 96 = s.sp.toNat at sp
      omega
    inputValid := src.symm ▸ caller.inputValid
    outputValid := dst.symm ▸ regionSlice_valid _ 0 32 caller.outputValid outFits
    stackValid := stk.symm ▸ nestedValid
    imageValid := image.symm ▸ caller.shaValid
    outputInput := fun p h => caller.outputInput p ⟨outputInside p h.1, src ▸ h.2⟩
    outputStack := fun p h => caller.stackOutput p ⟨inNested p (stk ▸ h.2), outputInside p h.1⟩
    outputImage := fun p h => caller.outputSHA p ⟨outputInside p h.1, image ▸ h.2⟩
    stackInput := fun p h => caller.stackInput p ⟨inNested p (stk ▸ h.1), src ▸ h.2⟩
    stackImage := fun p h => caller.stackSHA p ⟨inNested p (stk ▸ h.1), image ▸ h.2⟩
    inputRead := fun p h => grants.read _ _ (caller.inputRead p (src ▸ h)).2
    stackRead := fun p h => grants.read _ _ (caller.stackRead p (inNested p (stk ▸ h))).2
    stackWrite := fun p h => by
      change tested.mem.canWrite p 1 = true
      rw [grants.write]
      exact (caller.stackWrite p (inNested p (stk ▸ h))).2
    outputWrite := fun p h => by
      change tested.mem.canWrite p 1 = true
      rw [grants.write]
      exact (caller.outputWrite p (outputInside p h)).2 }
  have actual : EncodedByteList callee.mem (callee.readReg64 .x0) input := by
    change EncodedByteList cleared.mem (callee.readReg64 .x0) input
    rw [calleeIn, ← ready.source]
    exact ready.encoding
  have entry := establish_sha_entry caller.layout caller.fits caller.sizeBound caller.lengthBound actual resources rfl
    (show callee.status = .Running from ready.live)
  refine ⟨tested, _, beforeCall, ?_, ?_, branch, beforeCall.keeps_code caller.keyLoaded, ready.stack, testedIn,
    testedOut, entry, ?_, ?_, grants, ?_, ?_, ?_⟩
  · rw [List.length_append, initialLength, testLength]
  · have modelPC : cleared.pc = routineAddress (acceleratedKeyModelBase keyBase) key + 0x2c#64 := by
      rw [accelerated_key_model_base]
      exact ready.pc
    have trace := key_test_events (acceleratedKeyModelBase keyBase) cleared (BitVec.ofNat 64 input.bytes.size)
      modelPC ready.encoding.count countReadable
    have lengthy : decide (64 < (BitVec.ofNat 64 input.bytes.size).toNat) = true := by
      apply decide_eq_true
      have := caller.lengthBound
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact long
    rw [lengthy, ready.stack, ready.source] at trace
    have same : rangeEvents (armKey os false) 0x2c 3 cleared =
        keyTestEvents (acceleratedKeyModelBase keyBase) (s.sp - 96#64) (s.readReg64 .x0) true := by
      simpa only [rangeEvents, scalar_guard_decode] using trace
    exact congrArg₂ List.append initialTrace same
  · intro i
    change cleared.mem.read8 (tested.readReg64 .x1 + BitVec.ofNat 64 i.val) = _
    rw [testedOut, ← ready.dest]
    exact ready.zero i
  · intro i
    rw [testedOut]
    have inside := caller_region_contains_offset _ caller.outputValid i.val i.isLt
    have outside := caller_outside_delta nested nestedValid _ (fun h => caller.stackOutput _ ⟨inNested _ h, inside⟩)
    rw [← stk] at outside
    exact outside
  · have same : keyPlatform tested = keyPlatform cleared := by
      simp (config := {decide := true}) [keyPlatform, tested, keyTestState, Arm64.Reg.x2,
        Arm64.State.setPC, Arm64.State.setPState, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write]
    exact same.trans ready.platform
  · exact ready.spill
  · exact ready.frame

end Crypto.HMACSHA256.ARM64
