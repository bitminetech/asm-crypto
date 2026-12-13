import Proofs.HMACSHA256.X86AcceleratedKeyPrelude

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open KeyProfile
open scoped Crypto.HMACSHA256.X86_64

def acceleratedSHAArgs (s : Cpu) : Cpu :=
  let regs := (s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rbp)
  {s with regs, rip := s.rip + 6#64}

def profileSHAEnter (fast : Bool) (os : System) (base : Val) (s : Cpu) : Cpu :=
  relocatedKeyCall os fast base (acceleratedSHAArgs s)

def profileKeyInvokeCode (fast : Bool) (os : System) : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
   ⟨.call (.rel (BitVec.ofInt 64 (x86SHAOffset os fast - 0x44))), 5⟩]

def profileKeyInvokeEvents (fast : Bool) (os : System) (base sp : Val) : List Event :=
  staticEvents (base + 0x39#64) (profileKeyInvokeCode fast os)
    [[], [], [⟨true, sp - 8#64, 8⟩]]

private theorem invoke_decode (fast : Bool) (os : System) :
    decodeRange (x86Key os fast) 0x39 3 = some (profileKeyInvokeCode fast os) := by
  cases fast <;> cases os <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem profile_key_invoke (fast : Bool) (os : System) (base : Val) (s tested : Cpu) (input : ByteList) (extent : Nat)
    (authority : Authority) (caller : ProfileKeyCaller fast os base s input extent authority)
    (pc : tested.rip = base + 0x39#64) (sp : tested.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : tested.ms = none) (direction : tested.flags.df = false)
    (loaded : (x86Key os fast).Loaded base tested.mem.read) :
    ProfileRoutineSteps (x86Key os fast) base (profileKeyAuthority fast os base s extent authority) tested
      (profileKeyInvokeEvents fast os base (s.regs.get .rsp - 56#64)) (profileSHAEnter fast os base tested) := by
  let auth := profileKeyAuthority fast os base s extent authority
  let work := profileKeyFrame fast s
  let slot := regionSlice work (profileKeyFrameBytes fast - 64) 8
  let disp := BitVec.ofInt 64 (x86SHAOffset os fast - 0x44)
  let mid : Cpu := {tested with regs := tested.regs.set .rdi (tested.regs.get .rbx), rip := tested.rip + 3#64}
  let args := acceleratedSHAArgs tested
  have sizeEq : ∀ i < (x86Key os fast).image.size, canonical (base + BitVec.ofNat 64 i) = true ∧
      auth.executable (base + BitVec.ofNat 64 i) := by
    intro i hi
    have hit := caller_region_contains_offset (profileKeyText fast os base) caller.keyValid i hi
    exact ⟨(caller.keyExecute _ hit).1, (caller.keyExecute _ hit).2, .inl (.inr (.inl hit))⟩
  have profileBase : routineAddress base (x86Key os fast) = base := BitVec.add_zero _
  have text (i : Nat) (hi : i < (x86Key os fast).image.size) :
      canonical (routineAddress base (x86Key os fast) + BitVec.ofNat 64 i) = true ∧
      auth.executable (routineAddress base (x86Key os fast) + BitVec.ofNat 64 i) := by
    rw [profileBase]
    exact sizeEq i hi
  have immutable (i : Nat) (hi : i < (x86Key os fast).image.size) :
      ¬ auth.writable (base + BitVec.ofNat 64 i) := by
    intro writes
    have hit := caller_region_contains_offset (profileKeyText fast os base) caller.keyValid i hi
    exact writes.2.elim (fun h => caller.stackKey _ ⟨h, hit⟩) (fun h => caller.outputKey _ ⟨h, hit⟩)
  have slotBase : slot.base = tested.regs.get .rsp - 8#64 := by
    rw [sp, BitVec.sub_sub]
    cases fast
    · exact congrArg Region.base (stackRegion_slice (s.regs.get .rsp) 568 504 8 (by decide))
    · exact congrArg Region.base (stackRegion_slice (s.regs.get .rsp) 200 136 8 (by decide))
  have pushWrite (j : Nat) (hj : j < 8) :
      canonical (tested.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧
      auth.writable (tested.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) := by
    rw [← slotBase]
    have valid := stackRegion_valid _ (profileKeyFrameBytes fast) caller.available
    have fits : profileKeyFrameBytes fast - 64 + 8 ≤ work.bytes := by change profileKeyFrameBytes fast - 64 + 8 ≤ profileKeyFrameBytes fast; cases fast <;> decide
    have hit := regionSlice_inside work (profileKeyFrameBytes fast - 64) 8 valid fits _
      (caller_region_contains_offset slot (regionSlice_valid work (profileKeyFrameBytes fast - 64) 8 valid fits) j hj)
    exact ⟨(caller.stackWrite _ hit).1, (caller.stackWrite _ hit).2, .inl hit⟩
  have first : step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ tested = mid := move_reg _ _ _ _ live
  have second : step ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ mid = args := by
    rw [move_reg mid .rsi .rbp 3 (show mid.ms = none from live)]
    simp (config := {decide := true}) [mid, args, acceleratedSHAArgs, Regs.get_set_ne, BitVec.add_assoc]
  have midPC : mid.rip = base + 0x3c#64 := by
    change tested.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have argsSP : args.regs.get .rsp = tested.regs.get .rsp := by
    simp (config := {decide := true}) [args, acceleratedSHAArgs, Regs.get_set_ne]
  have argsPC : args.rip = base + 0x3f#64 := by
    change tested.rip + 6#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have target : canonical (relocatedKeyTarget os fast base) = true := by
    have hit := caller_region_contains_offset (profileSHAText fast os base) caller.shaValid 0
      (by cases fast <;> simp only [profileSHAText, if_false, if_true, Bool.false_eq_true] <;> decide +kernel)
    simpa only [BitVec.add_zero] using (caller.shaExecute _ hit).1
  have call : step ⟨.call (.rel disp), 5⟩ args = profileSHAEnter fast os base tested := by
    have decoded : decodeRange (x86Key os fast) 0x3f 1 = some [⟨.call (.rel disp), 5⟩] := by
      cases fast <;> cases os <;> decide +kernel
    have ran := relocated_key_call os fast base args argsPC live target
    simpa only [runRange, decoded, Option.map_some, Option.some.injEq, X86.run, List.foldl_cons,
      List.foldl_nil] using ran
  have ready : RangeReady (x86Key os fast) base auth 0x39 tested (profileKeyInvokeCode fast os) := by
    refine range_ready_of_events (invoke_decode fast os) (by cases fast <;> cases os <;> decide +kernel) (by cases fast <;> cases os <;> decide +kernel)
      ?_ text ?_ ?_ ?_
    · cases fast <;> cases os <;> unfold profileKeyInvokeCode <;> hmac_x86_known
    · simp only [profileKeyInvokeCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil,
        first, second, profileBase, pc, midPC, argsPC, BitVec.add_assoc]
      rfl
    · simp only [profileKeyInvokeCode, rangeStates, first, second, List.mem_cons, List.not_mem_nil, or_false]
      rintro state (rfl | rfl | rfl) <;> exact ⟨live, direction⟩
    · intro event retired a seen p hit
      have events := And.intro retired seen
      simp only [profileKeyInvokeCode, rangeEvents, first, second, localAccesses, dataAccesses, operandAccess,
        List.append_nil, List.nil_append, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false, argsSP] at events
      rcases events with ⟨h | h | h, present⟩ <;> rw [h] at present
      · exact False.elim (List.not_mem_nil present)
      · exact False.elim (List.not_mem_nil present)
      · obtain rfl : a = ⟨true, tested.regs.get .rsp - 8#64, 8⟩ := List.mem_singleton.mp present
        exact word_rights auth true _ pushWrite p hit
  have localPath := profile_ready_range_executes _ _ _ _ _ _ profileBase loaded immutable ready
  have ret : X86.run (profileKeyInvokeCode fast os) tested = profileSHAEnter fast os base tested := by
    simp only [profileKeyInvokeCode, X86.run, List.foldl_cons, List.foldl_nil, first, second]
    exact call
  have events : rangeEvents (profileKeyInvokeCode fast os) tested =
      profileKeyInvokeEvents fast os base (s.regs.get .rsp - 56#64) := by
    simp only [profileKeyInvokeEvents, staticEvents, profileKeyInvokeCode, rangeEvents,
      rangeAddresses, first, second, localAccesses, dataAccesses, operandAccess, List.append_nil, List.nil_append,
      Option.getD_some, argsSP, sp, argsPC, midPC, pc, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  rw [ret, events] at localPath
  exact localPath

theorem profile_sha_registers (fast : Bool) (os : System) (base : Val) (tested : Cpu) :
    let call := profileSHAEnter fast os base tested
    call.regs.get .rdi = tested.regs.get .rbx ∧ call.regs.get .rsi = tested.regs.get .rbp ∧
    call.regs.get .rsp = tested.regs.get .rsp - 8#64 ∧
    call.mem = tested.mem.writeSize .q (tested.regs.get .rsp - 8#64) (tested.rip + 11#64) := by
  simp (config := {decide := true}) [profileSHAEnter, acceleratedSHAArgs, relocatedKeyCall,
    Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Size.bytes, Value.writeView_q,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

abbrev acceleratedSHAEnter := profileSHAEnter true
abbrev acceleratedKeyInvokeCode := profileKeyInvokeCode true
abbrev acceleratedKeyInvokeEvents := profileKeyInvokeEvents true
abbrev accelerated_key_invoke := profile_key_invoke true
abbrev accelerated_sha_registers := profile_sha_registers true

private theorem byteArray_getBang (xs : ByteArray) (j : Nat) : xs.get! j = xs[j]! := by
  rcases xs with ⟨bytes⟩
  by_cases h : j < bytes.size
  · rw [ByteArray.get!, getElem!_pos bytes j h, getElem!_pos _ j h]
    rfl
  · rw [ByteArray.get!, getElem!_neg bytes j h, getElem!_neg _ j h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem accelerated_key_establish_sha (os : System) (base : Val) (s tested : Cpu) (input : ByteList)
    (extent : Nat) (auth : Authority) (caller : AcceleratedKeyCaller os base s input extent auth)
    (atCall : tested.rip = base + 0x39#64) (testSP : tested.regs.get .rsp = s.regs.get .rsp - 56#64)
    (testSrc : tested.regs.get .rbx = s.regs.get .rdi) (testDst : tested.regs.get .rbp = s.regs.get .rsi)
    (live : tested.ms = none)
    (encoding : EncodedByteList (byteView tested.mem) (s.regs.get .rdi) input)
    (preFrame : ∀ p, ¬ (regionSlice (acceleratedKeyFrame s) 152 48).Contains p →
      ¬ (keyOutput s).Contains p → tested.mem.read p = s.mem.read p) :
    let target := relocatedKeyTarget os true base
    let call := acceleratedSHAEnter os base tested
    Crypto.X86_64.SHA.CallerEntry target call input extent auth ∧
    (∀ p, ¬ (regionSlice (acceleratedKeyFrame s) 136 8).Contains p → call.mem.read p = tested.mem.read p) ∧
    (call.mem.readSize .q (call.regs.get .rsp) = base + 0x44#64) := by
  let target := relocatedKeyTarget os true base
  let sp := s.regs.get .rsp
  let work := acceleratedKeyFrame s
  let slot := regionSlice work 136 8
  let nest := regionSlice work 0 136
  let d := regionSlice (keyOutput s) 0 32
  let call := acceleratedSHAEnter os base tested
  let memory := Crypto.X86_64.SHA.callMemory target call extent
  obtain ⟨inReg, outReg, spReg, push⟩ := accelerated_sha_registers os base tested
  have inputPtr := inReg.trans testSrc
  have outPtr := outReg.trans testDst
  have slotAddr : slot.base = call.regs.get .rsp := by
    rw [spReg, testSP, BitVec.sub_sub]
    exact congrArg Region.base (stackRegion_slice sp 200 136 8 (by decide))
  have stack := stackRegion_valid sp 200 caller.available
  have fits (a n : Nat) (h : a + n ≤ 200) : a + n ≤ work.bytes := h
  have valid (a n : Nat) (h : a + n ≤ 200) : (regionSlice work a n).Valid :=
    regionSlice_valid _ _ _ stack (fits _ _ h)
  have inWork (a n : Nat) (h : a + n ≤ 200) (p : Val) (hit : (regionSlice work a n).Contains p) :
      work.Contains p := regionSlice_inside _ _ _ stack (fits _ _ h) p hit
  have keepPush (p : Val) (off : ¬ slot.Contains p) : call.mem.read p = tested.mem.read p := by
    rw [push, ← spReg, ← slotAddr]
    exact store64_outside _ _ _ _ (caller_outside_delta slot (valid 136 8 (by decide)) p off)
  have keyReturn : call.mem.readSize .q (call.regs.get .rsp) = base + 0x44#64 := by
    rw [push, spReg, read64_write64, atCall, BitVec.add_assoc]
    rfl
  have inRegion : memory.input = keyInput s extent := by
    change (⟨call.regs.get .rdi, extent⟩ : Region) = _
    rw [inputPtr]
    rfl
  have outRegion : memory.digest = d := by
    change (⟨call.regs.get .rsi, 32⟩ : Region) = _
    simp [show call.regs.get .rsi = s.regs.get .rsi from outPtr, d, regionSlice, keyOutput]
  have frameRegion : memory.frame = nest := by
    change (⟨call.regs.get .rsp - 136#64, 136⟩ : Region) = _
    rw [spReg, testSP, BitVec.sub_sub, BitVec.sub_sub]
    exact (stackRegion_slice sp 200 0 136 (by decide)).symm
  have slotRegion : Crypto.X86_64.SHA.returnSlot call = slot := by
    change (⟨call.regs.get .rsp, 8⟩ : Region) = _
    rw [← slotAddr]
    rfl
  have outFits : 0 + 32 ≤ (keyOutput s).bytes := by change 32 ≤ 64; decide
  have outputInside (p : Val) (h : memory.digest.Contains p) : (keyOutput s).Contains p :=
    regionSlice_inside _ _ _ caller.outputValid outFits p (by change d.Contains p; rw [← outRegion]; exact h)
  have frameInside (p : Val) (h : memory.frame.Contains p) : work.Contains p :=
    inWork 0 136 (by decide) p (by change nest.Contains p; rw [← frameRegion]; exact h)
  have slotInside (p : Val) (h : (Crypto.X86_64.SHA.returnSlot call).Contains p) : work.Contains p :=
    inWork 136 8 (by decide) p (by change slot.Contains p; rw [← slotRegion]; exact h)
  have validEntry : memory.Valid input auth := {
    layout := caller.layout
    sizeFits := caller.sizeBound
    extent := inRegion.symm ▸ caller.accessible
    inputValid := inRegion.symm ▸ caller.inputValid
    digestValid := outRegion.symm ▸ regionSlice_valid _ _ _ caller.outputValid outFits
    frameValid := frameRegion.symm ▸ valid 0 136 (by decide)
    imageValid := caller.shaValid
    inputAligned := by change (call.regs.get .rdi).toNat % 8 = 0; rw [inputPtr]; exact caller.inputAligned
    digestAligned := by change (call.regs.get .rsi).toNat % 8 = 0; rw [outPtr]; exact caller.outputAligned
    digestInput := fun p h => caller.outputInput p ⟨outputInside p h.1, inRegion ▸ h.2⟩
    digestFrame := fun p h => caller.stackOutput p ⟨frameInside p h.2, outputInside p h.1⟩
    digestImage := fun p h => caller.outputSHA p ⟨outputInside p h.1, h.2⟩
    frameInput := fun p h => caller.stackInput p ⟨frameInside p h.1, inRegion ▸ h.2⟩
    frameImage := fun p h => caller.stackSHA p ⟨frameInside p h.1, h.2⟩
    inputRead := fun p h => (caller.inputRead p (inRegion ▸ h)).2
    frameRead := fun p h => (caller.stackRead p (frameInside p h)).2
    imageRead := fun p h => (caller.shaRead p h).2
    frameWrite := fun p h => (caller.stackWrite p (frameInside p h)).2
    digestWrite := fun p h => (caller.outputWrite p (outputInside p h)).2 }
  have slotWidth : 64 ≤ sp.toNat := by have orig : 200 ≤ sp.toNat := caller.available; omega
  have alignment : (call.regs.get .rsp).toNat % 16 = 8 := by
    rw [spReg, testSP, BitVec.sub_sub]
    have value := frame_base_end sp 64 slotWidth
    have align := caller.aligned
    change sp.toNat % 16 = 8 at align
    change (sp - 64#64).toNat % 16 = 8
    omega
  have available : 136 ≤ (call.regs.get .rsp).toNat := by
    rw [spReg, testSP, BitVec.sub_sub]
    have value := frame_base_end sp 64 slotWidth
    have orig : 200 ≤ sp.toNat := caller.available
    change 136 ≤ (sp - 64#64).toNat
    omega
  have encoded : EncodedByteList (byteView call.mem) (call.regs.get .rdi) input := by
    rw [inputPtr]
    apply encoding.preserved caller.layout caller.accessible caller.inputValid
    intro p hit
    exact congrArg (fun b => some (none, b))
      (keepPush p (fun h => caller.stackInput p ⟨inWork 136 8 (by decide) p h, hit⟩))
  have code : Crypto.X86_64.SHA.ImageLoaded target call := by
    intro i hi
    let p := target + BitVec.ofNat 64 i
    have hit := caller_region_contains_offset (acceleratedSHAText os base) caller.shaValid i hi
    have old := preFrame p (fun h => caller.stackSHA p ⟨inWork 152 48 (by decide) p h, hit⟩)
      (fun h => caller.outputSHA p ⟨h, hit⟩)
    exact (keepPush p (fun h => caller.stackSHA p ⟨inWork 136 8 (by decide) p h, hit⟩)).trans
      (old.trans (caller.shaLoaded i hi))
  have countBound : input.bytes.size < 2^64 := by have := caller.lengthBound; omega
  have returnCanonical : canonical (base + 0x44#64) = true := by
    have good : 0x44 < (acceleratedKeyText os base).bytes := by change 0x44 < (x86Key os true).image.size; cases os <;> decide +kernel
    exact (caller.keyExecute _ (caller_region_contains_offset _ caller.keyValid 0x44 good)).1
  refine ⟨{
    memory := validEntry
    baseAligned := caller.shaBaseAligned
    stackAligned := alignment
    stackAvailable := available
    limit := caller.lengthBound
    loaded := code
    live := by simp [Cpu.stopped, profileSHAEnter, acceleratedSHAArgs, relocatedKeyCall, Cpu.push,
      Cpu.setRip, Cpu.setReg, Cpu.writeMem, live]
    pc := rfl
    canonical := ?_
    execute := ?_
    slotValid := slotRegion.symm ▸ valid 136 8 (by decide)
    slotOutput := fun p h => caller.stackOutput p ⟨slotInside p h.1, outputInside p h.2⟩
    slotRead := fun p h => ⟨(caller.stackRead p (slotInside p h)).2, (caller.stackRead p (slotInside p h)).1⟩
    returnCanonical := keyReturn.symm ▸ returnCanonical
    size := by rw [byteView_read64]; exact encoded.size
    offset := by rw [byteView_read64]; exact encoded.offset
    count := ?_
    bytes := fun i => by
      rw [← byteView_read]
      simpa only [byteArray_getBang] using encoded.bytes i }, keepPush, keyReturn⟩
  · rintro p ((data | text) | (dst | frame))
    · exact (caller.inputRead p (inRegion ▸ data)).1
    · exact (caller.shaRead p text).1
    · exact (caller.outputWrite p (outputInside p dst)).1
    · exact (caller.stackRead p (frameInside p frame)).1
  · intro j hj
    have hi : j < Crypto.X86_64.SHA.image.size := hj.trans_le (by decide +kernel)
    exact (caller.shaExecute _ (caller_region_contains_offset _ caller.shaValid j hi)).2
  · rw [byteView_read64]
    change ((byteView call.mem).read64 (call.regs.get .rdi + 16#64)).toNat = _
    rw [encoded.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countBound]

end Crypto.HMACSHA256.X86_64
