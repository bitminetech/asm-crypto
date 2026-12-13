import Proofs.HMACSHA256.X86AcceleratedKeyEnterSHA
import Proofs.HMACSHA256.X86AcceleratedKeyReturn

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open KeyProfile

private theorem ofFn_byte {n : Nat} (f : Fin n → UInt8) (j : Fin n) :
    (ByteArray.mk (Array.ofFn f))[j.val]! = f j := by
  let block : ByteArray := ⟨Array.ofFn f⟩
  have bound : j.val < block.size := by
    simpa only [block, ByteArray.size, Array.size_ofFn] using j.isLt
  change block[j.val]! = f j
  rw [getElem!_pos block j.val bound]
  change (Array.ofFn f)[j.val] = f j
  exact Array.getElem_ofFn _

private theorem ofFn_byte_bits {n : Nat} (f : Fin n → BitVec 8) (j : Fin n) :
    f j = (ByteArray.mk (Array.ofFn (fun k => UInt8.ofNat (f k).toNat)))[j.val]!.toBitVec :=
  (by rw [UInt8.toBitVec_ofNat', BitVec.ofNat_toNat, BitVec.setWidth_eq] : f j = (UInt8.ofNat (f j).toNat).toBitVec).trans
    (congrArg UInt8.toBitVec (ofFn_byte (fun k => UInt8.ofNat (f k).toNat) j)).symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem accelerated_key_long_first_return (os : System) (base : Val) (s : Cpu) (input : ByteList)
    (extent : Nat) (authority : Authority) (caller : AcceleratedKeyCaller os base s input extent authority)
    (long : 64 < input.bytes.size) :
    let target := relocatedKeyTarget os true base
    let proofAuthority := acceleratedKeyAuthority os base s extent authority
    ∃ tested entered after out shaEvents,
      ProfileRoutineSteps (x86Key os true) base proofAuthority s
        (keyFrontEvents (acceleratedKeyModelBase base) s ++ acceleratedKeyInvokeEvents os base (s.regs.get .rsp - 56#64))
        entered ∧
      tested.rip = base + 0x39#64 ∧ tested.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
      tested.regs.get .rbx = s.regs.get .rdi ∧ tested.regs.get .rbp = s.regs.get .rsi ∧
      entered = acceleratedSHAEnter os base tested ∧
      Crypto.X86_64.SHA.CallerEntry target entered input extent authority ∧
      Crypto.X86_64.SHA.runObserved target (Crypto.X86_64.SHA.nativeCallCode input.bytes).length entered =
        some (after, shaEvents) ∧
      shaEvents.map Crypto.X86_64.SHA.Event.instruction = Crypto.X86_64.SHA.nativeCallCode input.bytes ∧
      Crypto.X86_64.SHA.NativeResult entered after input.bytes ∧
      ProfileRoutineSteps (x86Key os true) base proofAuthority after
        (frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64)) out ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.ms = none ∧ out.flags.df = s.flags.df ∧ out.regs.get .rax = 0 ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      (∀ i : Fin 64, out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = (hmacKey input)[i.val].toBitVec) ∧
      (∀ p, ¬ (acceleratedKeyFrame s).Contains p → ¬ (keyOutput s).Contains p → out.mem.read p = s.mem.read p) := by
  let target := relocatedKeyTarget os true base
  let work := acceleratedKeyFrame s
  let sp := s.regs.get .rsp
  obtain ⟨tested, front, testCode, testPC, testSP, testSrc, testDst, _, live, df, _, encoding, zeros, preFrame, preSpill⟩ :=
    accelerated_key_preflight os base s input extent authority caller
  have atCall : tested.rip = base + 0x39#64 := by simpa only [if_pos long] using testPC
  let entered := acceleratedSHAEnter os base tested
  let memory := Crypto.X86_64.SHA.callMemory target entered extent
  obtain ⟨entry, keepPush, callReturn⟩ :=
    accelerated_key_establish_sha os base s tested input extent authority caller atCall testSP testSrc testDst
      live encoding preFrame
  have invoke := accelerated_key_invoke os base s tested input extent authority caller atCall testSP live df testCode
  obtain ⟨after, shaEvents, hashRun, hashTape, result, hashSteps, _⟩ :=
    Crypto.X86_64.SHA.native_observed_first_return_with_steps target entered input.bytes entry.native
  have hashPlatform := hashSteps.platform (Crypto.X86_64.SHA.native_tape_platform input.bytes)
  have hashDF := congrArg (fun p => p.2.2.2.2) hashPlatform
  obtain ⟨_, outReg, spReg, _⟩ := accelerated_sha_registers os base tested
  have dest := outReg.trans testDst
  have outputFits : 0 + 32 ≤ (keyOutput s).bytes := by change 32 ≤ 64; decide
  have outputRegion : memory.digest = regionSlice (keyOutput s) 0 32 := by
    change (⟨(acceleratedSHAEnter os base tested).regs.get .rsi, 32⟩ : Region) = _
    simp [dest, regionSlice, keyOutput]
  have frameRegion : memory.frame = regionSlice work 0 136 := by
    change (⟨(acceleratedSHAEnter os base tested).regs.get .rsp - 136#64, 136⟩ : Region) = _
    rw [spReg, testSP, BitVec.sub_sub, BitVec.sub_sub]
    exact (stackRegion_slice sp 200 0 136 (by decide)).symm
  have valid : work.Valid := stackRegion_valid sp 200 caller.available
  have fits (a n : Nat) (h : a + n ≤ 200) : a + n ≤ work.bytes := h
  have inWork (a n : Nat) (h : a + n ≤ 200) (p : Val) (hit : (regionSlice work a n).Contains p) :
      work.Contains p := regionSlice_inside _ _ _ valid (fits _ _ h) p hit
  have outInside (p : Val) (h : memory.digest.Contains p) : (keyOutput s).Contains p :=
    regionSlice_inside _ _ _ caller.outputValid outputFits p (by rw [← outputRegion]; exact h)
  have frameKeep (p : Val) (off : ¬ memory.frame.Contains p) (out : ¬ memory.digest.Contains p) :
      after.mem.read p = entered.mem.read p := by
    apply result.frame p (Nat.le_trans (show 128 ≤ 136 by decide) (caller_outside_delta _ entry.memory.frameValid p off))
    intro j hj eq
    exact out (eq ▸ caller_region_contains_offset _ entry.memory.digestValid j hj)
  have frame (p : Val) (offStack : ¬ work.Contains p) (offOut : ¬ (keyOutput s).Contains p) :
      after.mem.read p = s.mem.read p := by
    have noSHA : ¬ memory.frame.Contains p := fun h => offStack (inWork 0 136 (by decide) p (frameRegion ▸ h))
    have noPush : ¬ (regionSlice work 136 8).Contains p := fun h => offStack (inWork 136 8 (by decide) p h)
    have noSaves : ¬ (regionSlice work 152 48).Contains p := fun h => offStack (inWork 152 48 (by decide) p h)
    exact (frameKeep p noSHA (fun h => offOut (outInside p h))).trans ((keepPush p noPush).trans (preFrame p noSaves offOut))
  have spill (p : Val) (hit : (regionSlice work 152 48).Contains p) :
      after.mem.read p = (enteredFrame .key s).mem.read p := by
    have h := inWork 152 48 (by decide) p hit
    have noSHA : ¬ memory.frame.Contains p := by
      rw [frameRegion]
      exact fun h => regionSlices_disjoint _ 0 136 152 48 valid (by decide) (fits _ _ (by decide)) p ⟨h, hit⟩
    have noPush : ¬ (regionSlice work 136 8).Contains p :=
      fun h => regionSlices_disjoint _ 136 8 152 48 valid (by decide) (fits _ _ (by decide)) p ⟨h, hit⟩
    have noOut : ¬ (keyOutput s).Contains p := fun dst => caller.stackOutput _ ⟨h, dst⟩
    exact (frameKeep p noSHA (fun h => noOut (outInside p h))).trans ((keepPush p noPush).trans (preSpill p noOut))
  have code : (x86Key os true).Loaded base after.mem.read := by
    intro i hi
    have hit := caller_region_contains_offset (acceleratedKeyText os base) caller.keyValid i hi
    exact (frame _ (fun h => caller.stackKey _ ⟨h,hit⟩) (fun h => caller.outputKey _ ⟨h,hit⟩)).trans
      (caller.keyLoaded i hi)
  have status : after.ms = none := by
    have alive := result.live
    cases h : after.ms with
    | none => rfl
    | some => simp [Cpu.stopped, h] at alive
  have stack : after.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.stack]
    change (acceleratedSHAEnter os base tested).regs.get .rsp + 8#64 = _
    rw [spReg, testSP, BitVec.sub_add_cancel]
  have direction : after.flags.df = false := hashDF.trans df
  obtain ⟨out, ret, finalSP, finalPC, finalLive, finalDF, finalStatus, saved, unchanged⟩ :=
    accelerated_key_return os base s after input extent authority caller (result.pc.trans callReturn) stack
      status direction result.status code spill frame
  refine ⟨tested, entered, after, out, shaEvents, front.append invoke, atCall, testSP, testSrc, testDst, rfl,
    entry, hashRun, hashTape, result, ret, finalSP, finalPC, finalLive, finalDF, finalStatus, saved, ?_, ?_⟩
  · intro i
    have pack : (hmacKey input)[i.val] = (EthLib.Base.packBytes (hmacKey input))[i.val]! := by
      rw [getElem!_pos _ _ (by change i.val < (hmacKey input).toArray.size; rw [(hmacKey input).size_toArray]; exact i.isLt)]
      rfl
    rw [pack, hmacKey_long_byte input long caller.lengthBound, unchanged]
    by_cases first : i.val < 32
    · rw [if_pos first, sha256_digest_eq_ethlib input caller.lengthBound]
      let j : Fin 32 := ⟨i.val, first⟩
      let block := Crypto.X86_64.SHA.outputBytes after.mem (s.regs.get .rsi)
      have blockEq : block = EthLib.Base.packBytes (EthLib.Cryptography.Hash.Sha256.hash32 input.bytes) := by
        unfold block
        rw [← show entered.regs.get .rsi = s.regs.get .rsi from dest]
        exact result.digest
      exact (ofFn_byte_bits (fun k => after.mem.read (s.regs.get .rsi + BitVec.ofNat 64 k.val)) j).trans
        (congrArg (fun bytes : ByteArray => bytes[j.val]!.toBitVec) blockEq)
    · rw [if_neg first]
      let p := s.regs.get .rsi + BitVec.ofNat 64 i.val
      have inDst := caller_region_contains_offset (keyOutput s) caller.outputValid i.val i.isLt
      have notStack : ¬ memory.frame.Contains p := fun h =>
        caller.stackOutput _ ⟨inWork 0 136 (by decide) _ (frameRegion ▸ h), inDst⟩
      have notPush : ¬ (regionSlice work 136 8).Contains p := fun h =>
        caller.stackOutput _ ⟨inWork 136 8 (by decide) _ h, inDst⟩
      have notDigest : ¬ memory.digest.Contains p := by
        intro h
        have delta : (p - s.regs.get .rsi).toNat = i.val := by
          rw [show p - s.regs.get .rsi = BitVec.ofNat 64 i.val from address_delta _ _,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
        have hit := h
        rw [outputRegion] at hit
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
