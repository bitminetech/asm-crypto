import Proofs.HMACSHA256.ARM64ScalarKeyLong
import Proofs.ARM64.ImportedSerialContract
import Proofs.ARM64.ImportedConfidentialCall

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

theorem scalar_sha_geometry (os : System) (base : Addr) (s tested : Arm64.State)
    (stk : tested.sp = s.sp - 96#64) (src : tested.readReg64 .x0 = s.readReg64 .x0)
    (dst : tested.readReg64 .x1 = s.readReg64 .x1) (extent : Nat) :
    let target := relocatedKeyTarget os false base
    let call := relocatedKeyCall os false base tested
    callerInput call extent = keyInput s extent ∧
    callerOutput call = regionSlice (keyOutput s) 0 32 ∧
    callerStack call = regionSlice (profileKeyFrame false s) 0 416 ∧
    callerImage target = profileSHAText false os base := by
  let call := relocatedKeyCall os false base tested
  have source : call.readReg64 .x0 = s.readReg64 .x0 := by
    simpa (config := {decide := true}) [call, relocatedKeyCall, reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x0] using src
  have dest : call.readReg64 .x1 = s.readReg64 .x1 := by
    simpa (config := {decide := true}) [call, relocatedKeyCall, reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x1] using dst
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [callerInput, source]
    rfl
  · change callerOutput call = _
    unfold callerOutput
    rw [dest]
    simp [regionSlice, keyOutput]
  · change (⟨tested.sp - 416#64, 416⟩ : Region) = _
    rw [stk, BitVec.sub_sub]
    exact (stackRegion_slice s.sp 512 0 416 (by decide)).symm

theorem scalar_sha_borrowed (os : System) (base : Addr) (s tested : Arm64.State)
    (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : ProfileKeyCaller false os base s input extent authority)
    (stk : tested.sp = s.sp - 96#64) (src : tested.readReg64 .x0 = s.readReg64 .x0)
    (dst : tested.readReg64 .x1 = s.readReg64 .x1)
    (entry : CallerEntry (relocatedKeyTarget os false base) (relocatedKeyCall os false base tested) input extent)
    (out : Arm64.State) (hash : List InstructionObservation)
    (serial : ShaCallResult (relocatedKeyTarget os false base) (relocatedKeyCall os false base tested) out input hash) :
    ∀ event ∈ hash, CallAccess (profileKeyScope false os base s extent) (observedAccessEvent event) := by
  let target := relocatedKeyTarget os false base
  let call := relocatedKeyCall os false base tested
  obtain ⟨incoming, digest, stack, image⟩ := scalar_sha_geometry os base s tested stk src dst extent
  have workValid : (profileKeyFrame false s).Valid := stackRegion_valid _ _ caller.available
  have inStack (p : Addr) (h : (callerStack call).Contains p) : (profileKeyFrame false s).Contains p :=
    regionSlice_inside _ 0 416 workValid (by change 416 ≤ 512; decide) p (stack ▸ h)
  have inOutput (p : Addr) (h : (callerOutput call).Contains p) : (keyOutput s).Contains p :=
    regionSlice_inside _ 0 32 caller.outputValid (by change 32 ≤ 64; decide) p (digest ▸ h)
  have payload : callerPayload call input = regionSlice (callerInput call extent) input.offset input.bytes.size := rfl
  have payloadFits : input.offset + input.bytes.size ≤ extent := by
    rcases entry.layout with ⟨_, _, offset, count⟩
    have accessible := entry.accessible
    omega
  have code := codeLoaded_iff.mp entry.loaded
  let view : PermissionViewInputs target call input extent authority := {
    layout := entry.layout
    size64 := entry.size64
    accessible := entry.accessible
    headerFits := entry.headerFits
    length := entry.length
    messageAligned := entry.messageAligned
    digestAligned := entry.digestAligned
    stackAligned := entry.stackAligned
    stackAvailable := entry.stackAvailable
    inputValid := entry.inputValid
    outputValid := entry.outputValid
    stackValid := entry.stackValid
    imageValid := entry.imageValid
    outputInput := entry.outputInput
    outputStack := entry.outputStack
    outputImage := entry.outputImage
    stackInput := entry.stackInput
    stackImage := entry.stackImage
    inputAccessible := fun p h => (caller.inputRead p (incoming ▸ h)).1
    headerRead := fun p h => (caller.inputRead p (incoming ▸ view_header_subset call extent entry.headerFits p h)).1
    payloadRead := fun p h => (caller.inputRead p
      (incoming ▸ regionSlice_inside _ _ _ entry.inputValid payloadFits p (payload ▸ h))).1
    stackRead := fun p h => (caller.stackRead p (inStack p h)).1
    stackWrite := fun p h => (caller.stackWrite p (inStack p h)).1
    outputWrite := fun p h => (caller.outputWrite p (inOutput p h)).1
    imageRead := fun p h => (caller.shaRead p (image ▸ h)).1
    imageExec := fun p h => caller.shaExecute p (image ▸ h)
    sizeValue := entry.sizeValue
    offsetValue := entry.offsetValue
    countValue := entry.countValue
    bytes := entry.bytes
    pc := entry.pc
    running := entry.running
    codeAligned := code.1
    codeBytes := fun i hi => (code.2.2 i hi).1 }
  obtain ⟨logicalOut, logicalObs, logical⟩ := sha256_logical_safe target call input extent authority view
  have sameInputs : SamePublicCall call (logicalState target call input) :=
    ⟨rfl, rfl, rfl, rfl, (logicalMemory_read64 target call input _).symm⟩
  have observations := (sha256_observations_equal target call (logicalState target call input) input.bytes input.bytes
    (caller_entry_inputs _ _ _ _ entry) (permission_view_inputs _ _ _ _ _ view) sameInputs rfl
    out logicalOut hash logicalObs serial.trace logical.observed).1
  have exclusive (p : Addr) (h : (shaBorrowScope target call extent).exclusive p) :
      (profileKeyScope false os base s extent).exclusive p := by
    rcases h with digestByte | stackByte
    · exact .inl (inOutput p digestByte)
    · exact .inr (inStack p stackByte)
  intro e he
  have own := observed_call_access target call input extent authority view logicalOut logicalObs logical e (observations ▸ he)
  refine ⟨?_, fun p h => exclusive p (own.2.1 p h), own.2.2⟩
  intro p h
  rcases own.1 p h with (inputByte | codeByte) | writable
  · exact .inl (.inl (incoming ▸ inputByte))
  · exact .inl (.inr (.inr (image ▸ codeByte)))
  · exact .inr (exclusive p writable)

end Crypto.HMACSHA256.ARM64
