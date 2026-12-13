import Proofs.HMACSHA256.X86ScalarKeyEnterSHA
import Proofs.HMACSHA256.X86AcceleratedKeyReturn

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open KeyProfile

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem scalar_key_long_first_return (os : System) (base : Val) (s : Cpu) (input : ByteList)
    (extent : Nat) (authority : Authority) (caller : ProfileKeyCaller false os base s input extent authority)
    (long : 64 < input.bytes.size) :
    let target := relocatedKeyTarget os false base
    let proofAuthority := profileKeyAuthority false os base s extent authority
    ∃ tested entered after out shaEvents,
      ProfileRoutineSteps (x86Key os false) base proofAuthority s
        (keyFrontEvents (acceleratedKeyModelBase base) s ++ profileKeyInvokeEvents false os base (s.regs.get .rsp - 56#64))
        entered ∧
      tested.rip = base + 0x39#64 ∧ tested.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
      tested.regs.get .rbx = s.regs.get .rdi ∧ tested.regs.get .rbp = s.regs.get .rsi ∧
      entered = profileSHAEnter false os base tested ∧
      PermissionEntry target entered input extent authority ∧
      NativeSerial target entered after input extent authority shaEvents ∧
      ProfileRoutineSteps (x86Key os false) base proofAuthority after
        (frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64)) out ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.ms = none ∧ out.flags.df = s.flags.df ∧ out.regs.get .rax = 0 ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      (∀ i : Fin 64, out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = (hmacKey input)[i.val].toBitVec) ∧
      (∀ p, ¬ (profileKeyFrame false s).Contains p → ¬ (keyOutput s).Contains p → out.mem.read p = s.mem.read p) := by
  let target := relocatedKeyTarget os false base
  let work := profileKeyFrame false s
  let sp := s.regs.get .rsp
  obtain ⟨tested, front, testCode, testPC, testSP, testSrc, testDst, _, live, df, _, encoding, zeros, preFrame, preSpill⟩ :=
    profile_key_preflight false os base s input extent authority caller
  have atCall : tested.rip = base + 0x39#64 := by simpa only [if_pos long] using testPC
  let entered := profileSHAEnter false os base tested
  obtain ⟨entry, keepPush, callReturn⟩ :=
    scalar_key_establish_sha os base s tested input extent authority caller atCall testSP testSrc testDst
      live encoding preFrame
  have invoke := profile_key_invoke false os base s tested input extent authority caller atCall testSP live df testCode
  obtain ⟨after, hash⟩ := sha256_native_serial entry
  have result := hash.result
  have hashDF := congrArg (fun p => p.2.2.2.2.2) hash.platform
  obtain ⟨_, outReg, spReg, _⟩ := profile_sha_registers false os base tested
  have dest := outReg.trans testDst
  have outputFits : 0 + 32 ≤ (keyOutput s).bytes := by change 32 ≤ 64; decide
  have digestRegion : outputRegion entered = regionSlice (keyOutput s) 0 32 := by
    change (⟨(profileSHAEnter false os base tested).regs.get .rsi, 32⟩ : Region) = _
    simp [dest, regionSlice, keyOutput]
  have frameRegion : Crypto.X86_64.stackRegion entered = regionSlice work 0 512 := by
    change (⟨(profileSHAEnter false os base tested).regs.get .rsp - 504#64, 512⟩ : Region) = _
    rw [spReg, testSP, BitVec.sub_sub, BitVec.sub_sub]
    exact (stackRegion_slice sp 568 0 512 (by decide)).symm
  have valid : work.Valid := stackRegion_valid sp 568 caller.available
  have fits (a n : Nat) (h : a + n ≤ 568) : a + n ≤ work.bytes := h
  have inWork (a n : Nat) (h : a + n ≤ 568) (p : Val) (hit : (regionSlice work a n).Contains p) :
      work.Contains p := regionSlice_inside _ _ _ valid (fits _ _ h) p hit
  have outInside (p : Val) (h : (outputRegion entered).Contains p) : (keyOutput s).Contains p :=
    regionSlice_inside _ _ _ caller.outputValid outputFits p (by rw [← digestRegion]; exact h)
  have frameKeep (p : Val) (off : ¬ (Crypto.X86_64.stackRegion entered).Contains p) (out : ¬ (outputRegion entered).Contains p) :
      after.mem.read p = entered.mem.read p := by
    exact result.frame p out off
  have frame (p : Val) (offStack : ¬ work.Contains p) (offOut : ¬ (keyOutput s).Contains p) :
      after.mem.read p = s.mem.read p := by
    have noSHA : ¬ (Crypto.X86_64.stackRegion entered).Contains p := fun h => offStack (inWork 0 512 (by decide) p (frameRegion ▸ h))
    have noPush : ¬ (regionSlice work 504 8).Contains p := fun h => offStack (inWork 504 8 (by decide) p h)
    have noSaves : ¬ (regionSlice work 520 48).Contains p := fun h => offStack (inWork 520 48 (by decide) p h)
    exact (frameKeep p noSHA (fun h => offOut (outInside p h))).trans ((keepPush p noPush).trans (preFrame p noSaves offOut))
  have spill (p : Val) (hit : (regionSlice work 520 48).Contains p) :
      after.mem.read p = (enteredFrame .key s).mem.read p := by
    have h := inWork 520 48 (by decide) p hit
    have noSHA : ¬ (Crypto.X86_64.stackRegion entered).Contains p := by
      rw [frameRegion]
      exact fun h => regionSlices_disjoint _ 0 512 520 48 valid (by decide) (fits _ _ (by decide)) p ⟨h, hit⟩
    have noPush : ¬ (regionSlice work 504 8).Contains p :=
      fun h => regionSlices_disjoint _ 504 8 520 48 valid (by decide) (fits _ _ (by decide)) p ⟨h, hit⟩
    have noOut : ¬ (keyOutput s).Contains p := fun dst => caller.stackOutput _ ⟨h, dst⟩
    exact (frameKeep p noSHA (fun h => noOut (outInside p h))).trans ((keepPush p noPush).trans (preSpill p noOut))
  have code : (x86Key os false).Loaded base after.mem.read := by
    intro i hi
    have hit := caller_region_contains_offset (profileKeyText false os base) caller.keyValid i hi
    exact (frame _ (fun h => caller.stackKey _ ⟨h,hit⟩) (fun h => caller.outputKey _ ⟨h,hit⟩)).trans
      (caller.keyLoaded i hi)
  have stack : after.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.stack]
    change (profileSHAEnter false os base tested).regs.get .rsp + 8#64 = _
    rw [spReg, testSP, BitVec.sub_add_cancel]
  have direction : after.flags.df = false := hashDF.trans df
  obtain ⟨out, ret, finalSP, finalPC, finalLive, finalDF, finalStatus, saved, unchanged⟩ :=
    profile_key_return false os base s after input extent authority caller (result.pc.trans callReturn) stack
      result.live direction result.status code spill frame
  refine ⟨tested, entered, after, out, callEvents target entered input, front.append invoke, atCall, testSP, testSrc, testDst, rfl,
    entry, hash, ret, finalSP, finalPC, finalLive, finalDF, finalStatus, saved, ?_, ?_⟩
  · intro i
    have pack : (hmacKey input)[i.val] = (EthLib.Base.packBytes (hmacKey input))[i.val]! := by
      rw [getElem!_pos _ _ (by change i.val < (hmacKey input).toArray.size; rw [(hmacKey input).size_toArray]; exact i.isLt)]
      rfl
    rw [pack, hmacKey_long_byte input long caller.lengthBound, unchanged]
    by_cases first : i.val < 32
    · rw [if_pos first]
      let j : Fin 32 := ⟨i.val, first⟩
      have digestByte := congrArg (fun v : Vector (BitVec 8) 32 => v[j.val]) result.digest
      simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map,
        byteView_read, dest] at digestByte
      rw [getElem!_pos _ _ (by
        change i.val < (sha256 input).2.toArray.size
        rw [Vector.size_toArray]
        exact first)]
      exact digestByte
    · rw [if_neg first]
      let p := s.regs.get .rsi + BitVec.ofNat 64 i.val
      have inDst := caller_region_contains_offset (keyOutput s) caller.outputValid i.val i.isLt
      have notStack : ¬ (Crypto.X86_64.stackRegion entered).Contains p := fun h =>
        caller.stackOutput _ ⟨inWork 0 512 (by decide) _ (frameRegion ▸ h), inDst⟩
      have notPush : ¬ (regionSlice work 504 8).Contains p := fun h =>
        caller.stackOutput _ ⟨inWork 504 8 (by decide) _ h, inDst⟩
      have notDigest : ¬ (outputRegion entered).Contains p := by
        intro h
        have delta : (p - s.regs.get .rsi).toNat = i.val := by
          rw [show p - s.regs.get .rsi = BitVec.ofNat 64 i.val from address_delta _ _,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
        have hit := h
        rw [digestRegion] at hit
        change (s.regs.get .rsi + 0#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.get .rsi + 0#64).toNat + 32 at hit
        rw [BitVec.add_zero] at hit
        rw [BitVec.toNat_sub] at delta
        have max := (s.regs.get .rsi).isLt
        omega
      exact (frameKeep p notStack notDigest).trans ((keepPush p notPush).trans (zeros i))
  · intro p offStack offOutput
    rw [unchanged]
    exact frame p offStack offOutput

end Crypto.HMACSHA256.X86_64
