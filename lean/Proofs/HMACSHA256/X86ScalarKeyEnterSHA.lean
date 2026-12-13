import Proofs.HMACSHA256.X86AcceleratedKeyEnterSHA
import Proofs.HMACSHA256.X86ShaResources

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open KeyProfile

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem scalar_key_establish_sha (os : System) (base : Val) (s tested : Cpu) (input : ByteList)
    (extent : Nat) (auth : Authority) (caller : ProfileKeyCaller false os base s input extent auth)
    (atCall : tested.rip = base + 0x39#64) (testSP : tested.regs.get .rsp = s.regs.get .rsp - 56#64)
    (testSrc : tested.regs.get .rbx = s.regs.get .rdi) (testDst : tested.regs.get .rbp = s.regs.get .rsi)
    (live : tested.ms = none)
    (encoding : EncodedByteList (byteView tested.mem) (s.regs.get .rdi) input)
    (preFrame : ∀ p, ¬ (regionSlice (profileKeyFrame false s) 520 48).Contains p →
      ¬ (keyOutput s).Contains p → tested.mem.read p = s.mem.read p) :
    let target := relocatedKeyTarget os false base
    let call := profileSHAEnter false os base tested
    PermissionEntry target call input extent auth ∧
    (∀ p, ¬ (regionSlice (profileKeyFrame false s) 504 8).Contains p → call.mem.read p = tested.mem.read p) ∧
    call.mem.readSize .q (call.regs.get .rsp) = base + 0x44#64 := by
  let target := relocatedKeyTarget os false base
  let sp := s.regs.get .rsp
  let work := profileKeyFrame false s
  let slot := regionSlice work 504 8
  let nest := regionSlice work 0 512
  let digest := regionSlice (keyOutput s) 0 32
  let call := profileSHAEnter false os base tested
  obtain ⟨inReg, outReg, spReg, push⟩ := profile_sha_registers false os base tested
  have inputPtr := inReg.trans testSrc
  have outPtr := outReg.trans testDst
  have slotAddr : slot.base = call.regs.get .rsp := by
    rw [spReg, testSP, BitVec.sub_sub]
    exact congrArg Region.base (stackRegion_slice sp 568 504 8 (by decide))
  have stack := stackRegion_valid sp 568 caller.available
  have fits (a n : Nat) (h : a + n ≤ 568) : a + n ≤ work.bytes := h
  have valid (a n : Nat) (h : a + n ≤ 568) : (regionSlice work a n).Valid :=
    regionSlice_valid _ _ _ stack (fits _ _ h)
  have inWork (a n : Nat) (h : a + n ≤ 568) (p : Val) (hit : (regionSlice work a n).Contains p) :
      work.Contains p := regionSlice_inside _ _ _ stack (fits _ _ h) p hit
  have keepPush (p : Val) (off : ¬ slot.Contains p) : call.mem.read p = tested.mem.read p := by
    rw [push, ← spReg, ← slotAddr]
    exact store64_outside _ _ _ _ (caller_outside_delta slot (valid 504 8 (by decide)) p off)
  have keyReturn : call.mem.readSize .q (call.regs.get .rsp) = base + 0x44#64 := by
    rw [push, spReg, read64_write64, atCall, BitVec.add_assoc]
    rfl
  have inRegion : inputRegion call extent = keyInput s extent := by
    change (⟨call.regs.get .rdi, extent⟩ : Region) = _
    rw [inputPtr]
    rfl
  have outRegion : outputRegion call = digest := by
    change (⟨call.regs.get .rsi, 32⟩ : Region) = _
    change (⟨(profileSHAEnter false os base tested).regs.get .rsi, 32⟩ : Region) = _
    rw [outPtr]
    simp [digest, regionSlice, keyOutput]
  have stackRegionEq : Crypto.X86_64.stackRegion call = nest := by
    change (⟨call.regs.get .rsp - 504#64, 512⟩ : Region) = _
    rw [spReg, testSP, BitVec.sub_sub, BitVec.sub_sub]
    exact (stackRegion_slice sp 568 0 512 (by decide)).symm
  have outFits : 0 + 32 ≤ (keyOutput s).bytes := by change 32 ≤ 64; decide
  have outputInside (p : Val) (h : (outputRegion call).Contains p) : (keyOutput s).Contains p :=
    regionSlice_inside _ _ _ caller.outputValid outFits p (by change digest.Contains p; rw [← outRegion]; exact h)
  have stackInside (p : Val) (h : (Crypto.X86_64.stackRegion call).Contains p) : work.Contains p :=
    inWork 0 512 (by decide) p (by change nest.Contains p; rw [← stackRegionEq]; exact h)
  have shaRegion : imageRegion target = profileSHAText false os base := rfl
  have srcCode : ImageLoaded target call.mem := by
    intro j hj
    have hit := caller_region_contains_offset _ caller.shaValid j hj
    change call.mem.read ((profileSHAText false os base).base + BitVec.ofNat 64 j) = _
    rw [keepPush _ (fun h => caller.stackSHA _ ⟨inWork 504 8 (by decide) _ h, hit⟩),
      preFrame _ (fun h => caller.stackSHA _ ⟨inWork 520 48 (by decide) _ h, hit⟩) (fun h => caller.outputSHA _ ⟨h, hit⟩)]
    exact caller.shaLoaded j hj
  have callEncoding : EncodedByteList (byteView call.mem) (call.regs.get .rdi) input := by
    rw [inputPtr]
    refine encoding.preserved caller.layout caller.accessible caller.inputValid (fun p hit => ?_)
    simp only [byteView, Arm64.Memory.ofFn,
      keepPush p (fun near => caller.stackInput p ⟨inWork 504 8 (by decide) p near, hit⟩)]
  have slotWidth : 64 ≤ sp.toNat := by have orig : 568 ≤ sp.toNat := caller.available; omega
  have alignment : (call.regs.get .rsp).toNat % 16 = 8 := by
    rw [spReg, testSP, BitVec.sub_sub]
    have value := frame_base_end sp 64 slotWidth
    have align : sp.toNat % 16 = 8 := caller.aligned
    change (sp - 64#64).toNat + 64 = sp.toNat at value
    change (sp - 64#64).toNat % 16 = 8
    omega
  have resources : ShaResources target call input extent auth := by
    apply ShaResources.of_caller_regions srcCode alignment (inputPtr.symm ▸ caller.inputAligned)
      (inRegion.symm ▸ caller.inputValid)
      (outRegion.symm ▸ regionSlice_valid _ _ _ caller.outputValid outFits)
      (stackRegionEq.symm ▸ valid 0 512 (by decide)) (shaRegion.symm ▸ caller.shaValid)
    · exact fun p h => caller.stackInput _ ⟨stackInside p h.2, inRegion ▸ h.1⟩
    · exact fun p h => caller.stackSHA _ ⟨stackInside p h.2, shaRegion ▸ h.1⟩
    · exact fun p h => caller.stackOutput _ ⟨stackInside p h.1, outputInside p h.2⟩
    · exact fun p h => caller.outputSHA _ ⟨outputInside p h.2, shaRegion ▸ h.1⟩
    · exact fun p h => caller.outputInput _ ⟨outputInside p h.2, inRegion ▸ h.1⟩
    · exact fun p h => (caller.shaRead p (shaRegion ▸ h)).1
    · exact fun p h => (caller.inputRead p (inRegion ▸ h)).1
    · exact fun p h => (caller.stackRead p (stackInside p h)).1
    · exact fun p h => (caller.outputWrite p (outputInside p h)).1
    · exact fun p h => (caller.inputRead p (inRegion ▸ h)).2
    · exact fun p h => (caller.shaRead p (shaRegion ▸ h)).2
    · exact fun p h => (caller.stackRead p (stackInside p h)).2
    · exact fun p h => (caller.stackWrite p (stackInside p h)).2
    · exact fun p h => (caller.outputWrite p (outputInside p h)).2
    · intro j hj
      exact (caller.shaExecute _ (caller_region_contains_offset _ caller.shaValid j
        (Nat.lt_of_lt_of_le hj (by change codeEnd ≤ image.size; decide +kernel)))).2
  have returnOK : canonical (call.mem.readSize .q (call.regs.get .rsp)) = true := by
    rw [keyReturn]
    exact (caller.keyExecute _ (caller_region_contains_offset _ caller.keyValid 0x44 (by change 68 < (x86Key os false).image.size; cases os <;> decide +kernel))).1
  have callLive : call.ms = none := live
  exact ⟨establish_sha_entry caller.layout caller.accessible caller.sizeBound caller.lengthBound callEncoding resources rfl callLive returnOK,
    keepPush, keyReturn⟩

end Crypto.HMACSHA256.X86_64
