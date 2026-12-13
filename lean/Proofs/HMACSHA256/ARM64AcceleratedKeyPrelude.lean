import Proofs.HMACSHA256.ARM64AcceleratedKeyCall
import Proofs.HMACSHA256.ARM64KeyResources

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.Keccak256 (CallMemory)
open KeyProfile

def profileKeyFrameBytes (fast : Bool) : Nat := if fast then 224 else 512

def profileKeySpillOffset (fast : Bool) : Nat := profileKeyFrameBytes fast - 96

theorem profileKeySpillEnd (fast : Bool) :
    profileKeySpillOffset fast + 96 = profileKeyFrameBytes fast := by cases fast <;> decide

def profileKeyFrame (fast : Bool) (s : Arm64.State) : Region := stackRegion s.sp (profileKeyFrameBytes fast)

theorem profileKeySpillBase (fast : Bool) (s : Arm64.State) :
    (regionSlice (profileKeyFrame fast s) (profileKeySpillOffset fast) 96).base = s.sp - 96#64 := by
  cases fast
  · exact congrArg Region.base (stackRegion_slice s.sp 512 416 96 (by decide))
  · exact congrArg Region.base (stackRegion_slice s.sp 224 128 96 (by decide))

def profileSHAText (fast : Bool) (os : System) (keyBase : Addr) : Region :=
  ⟨relocatedKeyTarget os fast keyBase, if fast then 960 else 896⟩

def profileKeyText (fast : Bool) (os : System) (keyBase : Addr) : Region :=
  ⟨keyBase, (armKey os fast).image.size⟩

/-- Directional caller grants on the original machine state. Linked code
segments and the read-only input need no mutual separation. -/
structure ProfileKeyCaller (fast : Bool) (os : System) (keyBase : Addr) (s : Arm64.State)
    (input : ByteList) (extent : Nat) (authority : Authority) : Prop where
  layout : input.WellFormed
  fits : input.size ≤ extent
  sizeBound : input.size < 2^64
  lengthBound : input.bytes.size < 2^61
  encoded : EncodedByteList s.mem (s.readReg64 .x0) input
  pc : s.pc = keyBase
  live : s.status = .Running
  aligned : s.sp.toNat % 16 = 0
  available : profileKeyFrameBytes fast ≤ s.sp.toNat
  inputAligned : (keyInput s extent).base.toNat % 8 = 0
  outputAligned : (keyOutput s).base.toNat % 8 = 0
  inputValid : (keyInput s extent).Valid
  outputValid : (keyOutput s).Valid
  shaValid : (profileSHAText fast os keyBase).Valid
  keyValid : (profileKeyText fast os keyBase).Valid
  stackInput : (profileKeyFrame fast s).Disjoint (keyInput s extent)
  stackOutput : (profileKeyFrame fast s).Disjoint (keyOutput s)
  stackSHA : (profileKeyFrame fast s).Disjoint (profileSHAText fast os keyBase)
  stackKey : (profileKeyFrame fast s).Disjoint (profileKeyText fast os keyBase)
  outputInput : (keyOutput s).Disjoint (keyInput s extent)
  outputSHA : (keyOutput s).Disjoint (profileSHAText fast os keyBase)
  outputKey : (keyOutput s).Disjoint (profileKeyText fast os keyBase)
  keyLoaded : (programAt (armKey os fast) keyBase).CodeLoaded s.mem
  shaLoaded : (if fast then Crypto.ARM64.SHA.program (relocatedKeyTarget os fast keyBase)
    else Crypto.ARM64.Imported.program (relocatedKeyTarget os fast keyBase)).CodeLoaded s.mem
  inputRead : ∀ p, (keyInput s extent).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  outputWrite : ∀ p, (keyOutput s).Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true
  stackRead : ∀ p, (profileKeyFrame fast s).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  stackWrite : ∀ p, (profileKeyFrame fast s).Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true
  shaRead : ∀ p, (profileSHAText fast os keyBase).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  shaExecute : ∀ p, (profileSHAText fast os keyBase).Contains p → authority.executable p
  keyExecute : ∀ p, (profileKeyText fast os keyBase).Contains p → authority.executable p

private theorem enter_decode (fast : Bool) (os : System) :
    decodeRange (armKey os fast) 0 7 = decodeRange key 0 7 := by
  cases fast <;> cases os <;> decide +kernel

private theorem zero_decode (fast : Bool) (os : System) :
    decodeRange (armKey os fast) 0x1c 4 = decodeRange key 0x1c 4 := by
  cases fast <;> cases os <;> decide +kernel

private theorem guard_decode (fast : Bool) (os : System) :
    decodeRange (armKey os fast) 0x2c 3 = decodeRange key 0x2c 3 := by
  cases fast <;> cases os <;> decide +kernel

def acceleratedKeyModelBase (keyBase : Addr) : Addr :=
  keyBase - BitVec.ofInt 64 key.offset

theorem accelerated_key_model_base (keyBase : Addr) :
    routineAddress (acceleratedKeyModelBase keyBase) key = keyBase := BitVec.sub_add_cancel _ _

def acceleratedKeyClearTrace (keyBase : Addr) (s : Arm64.State) : List InstructionObservation :=
  frameEnterEvents keyBase s.sp 96#64 ++
    keyZeroEvents (acceleratedKeyModelBase keyBase) (s.sp - 96#64) (s.readReg64 .x1)

def acceleratedKeyLongPrefix (keyBase : Addr) (s : Arm64.State) : List InstructionObservation :=
  acceleratedKeyClearTrace keyBase s ++
    keyTestEvents (acceleratedKeyModelBase keyBase) (s.sp - 96#64) (s.readReg64 .x0) true

def acceleratedKeyReturnTrace (keyBase : Addr) (s : Arm64.State) : List InstructionObservation :=
  frameReturnEvents (keyBase + 0x78#64) (s.sp - 96#64) 96#64 (s.readReg64 .lr)

structure ClearedProfileKey (fast : Bool) (os : System) (keyBase : Addr) (s cleared : Arm64.State)
    (input : ByteList) : Prop where
  pc : cleared.pc = keyBase + 0x2c#64
  live : cleared.status = .Running
  loaded : (programAt (armKey os fast) keyBase).CodeLoaded cleared.mem
  stack : cleared.sp = s.sp - 96#64
  source : cleared.readReg64 .x0 = s.readReg64 .x0
  dest : cleared.readReg64 .x1 = s.readReg64 .x1
  encoding : EncodedByteList cleared.mem (cleared.readReg64 .x0) input
  grants : GrantsPreserved s.mem cleared.mem
  zero : ∀ i : Fin 64, cleared.mem.read8 (cleared.readReg64 .x1 + BitVec.ofNat 64 i.val) = 0#8
  platform : keyPlatform cleared = keyPlatform s
  spill : ∀ i : Fin 96, cleared.mem.cells (cleared.sp + BitVec.ofNat 64 i.val) =
      (enteredState s 96#64).mem.cells (cleared.sp + BitVec.ofNat 64 i.val)
  frame : ∀ p, ¬ (profileKeyFrame fast s).Contains p → ¬ (keyOutput s).Contains p →
      cleared.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4300000 in
theorem profile_key_clear (fast : Bool) (os : System) (keyBase : Addr) (s : Arm64.State)
    (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : ProfileKeyCaller fast os keyBase s input extent authority) :
    ∃ cleared events, RoutineLocalSteps (programAt (armKey os fast) keyBase) s events cleared ∧
      events.length = 11 ∧ events = acceleratedKeyClearTrace keyBase s ∧ ClearedProfileKey fast os keyBase s cleared input := by
  let work := profileKeyFrame fast s
  let spill := regionSlice work (profileKeySpillOffset fast) 96
  let start := enteredState s 96#64
  let cleared := (start.setMem (writeWords start.mem (start.readReg64 .x1) (fun _ => 0#64) 8)).setPC (start.pc + 16#64)
  have workValid : work.Valid := stackRegion_valid _ _ caller.available
  have spillFits : profileKeySpillOffset fast + 96 ≤ work.bytes := (profileKeySpillEnd fast).le
  have spillValid : spill.Valid := regionSlice_valid _ _ _ workValid spillFits
  have inSpill (p : Addr) (hit : spill.Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ workValid spillFits p hit
  have low : 96 ≤ s.sp.toNat := by
    have lower : 96 ≤ profileKeyFrameBytes fast := by cases fast <;> decide
    exact lower.trans caller.available
  have startSP : start.sp = s.sp - 96#64 := rfl
  have aligned : s.spAligned = true := by simp [Arm64.State.spAligned, stack_mask _ caller.aligned]
  have frameAligned : (s.sp - 96#64).toNat % 16 = 0 :=
    stackRegion_aligned _ 96 caller.aligned (by decide) low
  have spillBase : spill.base = start.sp :=
    profileKeySpillBase fast s
  have enterWrites (i : Fin 12) : s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← startSP, ← spillBase]
    exact caller_region_write _ spill spillValid (fun p h => (caller.stackWrite p (inSpill p h)).2) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega)
  have startIn : start.readReg64 .x0 = s.readReg64 .x0 :=
    by simp (config := {decide := true}) [start, enteredState, reg_write_gpr, Arm64.Reg.x0, Arm64.Reg.x29]
  have startOut : start.readReg64 .x1 = s.readReg64 .x1 :=
    by simp (config := {decide := true}) [start, enteredState, reg_write_gpr, Arm64.Reg.x1, Arm64.Reg.x29]
  have enter : runRange (armKey os fast) 0 7 s = some start := by
    simpa only [runRange, enter_decode] using enter_key s aligned (stack_mask _ frameAligned) enterWrites
  have enterSupported : rangeSupported (armKey os fast) 0 7 = true := by cases fast <;> cases os <;> decide +kernel
  obtain ⟨prologue, prologueLength⟩ := routine_range_observes
    (by simpa only [BitVec.add_zero] using caller.pc) (by decide) caller.keyLoaded
    enterSupported enter (show start.status = .Running from caller.live)
  have prologueGrants := run_range_grants enterSupported enter
  have startPC : start.pc = keyBase + 0x1c#64 := by
    change s.pc + 28#64 = _
    rw [caller.pc]
  have clearWrite (i : Fin 8) : start.mem.canWrite (start.readReg64 .x1 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [startOut, prologueGrants.write]
    exact caller_region_write _ _ caller.outputValid (fun p h => (caller.outputWrite p h).2) (8 * i.val) 8
      (by have := i.isLt; change _ ≤ 64; omega)
  have zeroRun : runRange key 0x1c 4 start = some cleared := key_zero start clearWrite
  have clearRun : runRange (armKey os fast) 0x1c 4 start = some cleared := by
    simpa only [runRange, zero_decode] using zeroRun
  have clearSupported : rangeSupported (armKey os fast) 0x1c 4 = true := by cases fast <;> cases os <;> decide +kernel
  obtain ⟨zero, zeroLength⟩ := routine_range_observes startPC (by decide) (prologue.keeps_code caller.keyLoaded)
    clearSupported clearRun (show cleared.status = .Running from caller.live)
  have initial := prologue.append zero
  have initialGrants := prologueGrants.trans (run_range_grants clearSupported clearRun)
  obtain ⟨zeroed, zeroRange, zeros, zeroFrame⟩ := key_zero_byte start clearWrite
  have same := Option.some.inj (zeroRange.symm.trans zeroRun)
  subst zeroed
  have clearedPC : cleared.pc = keyBase + 0x2c#64 := by
    change start.pc + 16#64 = _
    rw [startPC, BitVec.add_assoc]
    rfl
  have clearedIn : cleared.readReg64 .x0 = s.readReg64 .x0 := startIn
  have clearedOut : cleared.readReg64 .x1 = s.readReg64 .x1 := startOut
  have clearElsewhere (p : Addr) (off : ¬ (keyOutput s).Contains p) :
      cleared.mem.cells p = start.mem.cells p := by
    apply zeroFrame
    rw [startOut]
    exact caller_outside_delta _ caller.outputValid p off
  have spillElsewhere (p : Addr) (off : ¬ work.Contains p) : start.mem.cells p = s.mem.cells p := by
    have delta := caller_outside_delta spill spillValid p (fun h => off (inSpill p h))
    rw [spillBase, startSP] at delta
    exact writeWords_outside _ _ _ 12 p delta
  have inputHere : EncodedByteList cleared.mem (cleared.readReg64 .x0) input := by
    rw [clearedIn]
    apply caller.encoded.preserved caller.layout caller.fits caller.inputValid
    intro p inside
    exact (clearElsewhere p (fun h => caller.outputInput p ⟨h, inside⟩)).trans
      (spillElsewhere p (fun h => caller.stackInput p ⟨h, inside⟩))
  refine ⟨cleared, _, initial, ?_, ?_, ⟨clearedPC, caller.live, initial.keeps_code caller.keyLoaded,
    startSP, clearedIn, clearedOut, inputHere, initialGrants, zeros, ?_, ?_, ?_⟩⟩
  · rw [List.length_append, prologueLength, zeroLength]
  · have saveTrace := save_code_events s 96#64 aligned (stack_mask _ frameAligned) enterWrites
    have first : rangeEvents (armKey os fast) 0 7 s = frameEnterEvents keyBase s.sp 96#64 := by
      rw [← caller.pc]
      simpa only [rangeEvents, enter_decode, key_enter_decoded, Option.getD_some] using saveTrace
    have modelPC : start.pc = routineAddress (acceleratedKeyModelBase keyBase) key + 0x1c#64 := by
      rw [accelerated_key_model_base]
      exact startPC
    have copiedTrace := key_zero_events (acceleratedKeyModelBase keyBase) start modelPC clearWrite
    rw [startSP, startOut] at copiedTrace
    have second : rangeEvents (armKey os fast) 0x1c 4 start =
        keyZeroEvents (acceleratedKeyModelBase keyBase) (s.sp - 96#64) (s.readReg64 .x1) := by
      simpa only [rangeEvents, zero_decode] using copiedTrace
    exact congrArg₂ List.append first second
  · simp (config := {decide := true}) [keyPlatform, cleared, start, enteredState, Arm64.Reg.sp,
      Arm64.Reg.x29, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  · intro i
    change cleared.mem.cells (start.sp + BitVec.ofNat 64 i.val) = start.mem.cells _
    have inSaved : spill.Contains (start.sp + BitVec.ofNat 64 i.val) := by
      rw [← spillBase]
      exact caller_region_contains_offset spill spillValid i.val i.isLt
    exact clearElsewhere _ (fun hit => caller.stackOutput _ ⟨inSpill _ inSaved, hit⟩)
  · intro p offWork offOutput
    exact (clearElsewhere p offOutput).trans (spillElsewhere p offWork)

abbrev acceleratedKeyFrame := profileKeyFrame true
abbrev acceleratedKeyText := profileKeyText true
abbrev acceleratedSHAText := profileSHAText true
abbrev AcceleratedKeyCaller := ProfileKeyCaller true
abbrev accelerated_key_clear := profile_key_clear true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem accelerated_key_prepare_long (os : System) (keyBase : Addr) (s : Arm64.State)
    (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : AcceleratedKeyCaller os keyBase s input extent authority) (long : 64 < input.bytes.size) :
    ∃ tested events,
      RoutineLocalSteps (programAt (armKey os true) keyBase) s events tested ∧
      events.length = 14 ∧ events = acceleratedKeyLongPrefix keyBase s ∧ tested.pc = keyBase + 0x74#64 ∧
      (programAt (armKey os true) keyBase).CodeLoaded tested.mem ∧
      tested.sp = s.sp - 96#64 ∧ tested.readReg64 .x0 = s.readReg64 .x0 ∧
      tested.readReg64 .x1 = s.readReg64 .x1 ∧
      Crypto.ARM64.SHA.CallerEntry (relocatedKeyTarget os true keyBase)
        (relocatedKeyCall os true keyBase tested) input extent authority ∧
      (∀ i : Fin 64, tested.mem.read8 (tested.readReg64 .x1 + BitVec.ofNat 64 i.val) = 0#8) ∧
      (∀ i : Fin 64,
        128 ≤ (tested.readReg64 .x1 + BitVec.ofNat 64 i.val -
          Crypto.ARM64.SHA.stackBuffer (relocatedKeyCall os true keyBase tested)).toNat) ∧
      GrantsPreserved s.mem tested.mem ∧ keyPlatform tested = keyPlatform s ∧
      (∀ i : Fin 96, tested.mem.cells (tested.sp + BitVec.ofNat 64 i.val) =
        (enteredState s 96#64).mem.cells (tested.sp + BitVec.ofNat 64 i.val)) ∧
      (∀ p, ¬ (acceleratedKeyFrame s).Contains p → ¬ (keyOutput s).Contains p →
        tested.mem.cells p = s.mem.cells p) := by
  obtain ⟨cleared, _, initial, initialLength, initialTrace, ready⟩ := accelerated_key_clear os keyBase s input extent authority caller
  let work := acceleratedKeyFrame s
  let nested := regionSlice work 0 128
  let tested := keyTestState cleared (BitVec.ofNat 64 input.bytes.size)
  let callee := relocatedKeyCall os true keyBase tested
  have workValid : work.Valid := stackRegion_valid _ _ caller.available
  have nestedFits : 0 + 128 ≤ work.bytes := by change 128 ≤ 224; decide
  have nestedValid : nested.Valid := regionSlice_valid _ _ _ workValid nestedFits
  have inNested (p : Addr) (hit : nested.Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ workValid nestedFits p hit
  have low : 96 ≤ s.sp.toNat := by have available : 224 ≤ s.sp.toNat := caller.available; omega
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
  have compare : runRange (armKey os true) 0x2c 3 cleared = some tested := by
    simpa only [runRange, guard_decode] using
      key_length_test cleared (BitVec.ofNat 64 input.bytes.size) ready.encoding.count countReadable
  have guardSupported : rangeSupported (armKey os true) 0x2c 3 = true := by cases os <;> decide +kernel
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
  let memory := Crypto.ARM64.SHA.callMemory (relocatedKeyTarget os true keyBase) callee extent
  have stk : memory.frame = nested := by
    change (⟨cleared.sp - 128#64, 128⟩ : Region) = _
    rw [ready.stack, BitVec.sub_sub]
    exact (stackRegion_slice _ 224 0 128 (by decide)).symm
  have src : memory.input = keyInput s extent := by
    change (⟨callee.readReg64 .x0, extent⟩ : Region) = _
    rw [calleeIn]
    rfl
  have dst : memory.digest = regionSlice (keyOutput s) 0 32 := by
    change (⟨callee.readReg64 .x1, 32⟩ : Region) = _
    simp [calleeOut, regionSlice, keyOutput]
  have image : memory.image = profileSHAText true os keyBase := rfl
  have outFits : 0 + 32 ≤ (keyOutput s).bytes := by change 32 ≤ 64; decide
  have outputInside (p : Addr) (hit : memory.digest.Contains p) : (keyOutput s).Contains p :=
    regionSlice_inside _ 0 32 caller.outputValid outFits p (dst ▸ hit)
  have valid : memory.Valid input authority := {
    layout := caller.layout
    sizeFits := caller.sizeBound
    extent := by rw [src]; exact caller.fits
    inputValid := src.symm ▸ caller.inputValid
    digestValid := dst.symm ▸ regionSlice_valid _ 0 32 caller.outputValid outFits
    frameValid := stk.symm ▸ nestedValid
    imageValid := image.symm ▸ caller.shaValid
    inputAligned := src.symm ▸ caller.inputAligned
    digestAligned := by change (callee.readReg64 .x1).toNat % 8 = 0; rw [calleeOut]; exact caller.outputAligned
    digestInput := fun p h => caller.outputInput p ⟨outputInside p h.1, src ▸ h.2⟩
    digestFrame := fun p h => caller.stackOutput p ⟨inNested p (stk ▸ h.2), outputInside p h.1⟩
    digestImage := fun p h => caller.outputSHA p ⟨outputInside p h.1, image ▸ h.2⟩
    frameInput := fun p h => caller.stackInput p ⟨inNested p (stk ▸ h.1), src ▸ h.2⟩
    frameImage := fun p h => caller.stackSHA p ⟨inNested p (stk ▸ h.1), image ▸ h.2⟩
    inputRead := fun p h => (caller.inputRead p (src ▸ h)).1
    frameRead := fun p h => (caller.stackRead p (inNested p (stk ▸ h))).1
    imageRead := fun p h => (caller.shaRead p (image ▸ h)).1
    frameWrite := fun p h => (caller.stackWrite p (inNested p (stk ▸ h))).1
    digestWrite := fun p h => (caller.outputWrite p (outputInside p h)).1 }
  have entry : Crypto.ARM64.SHA.CallerEntry (relocatedKeyTarget os true keyBase) callee input extent authority := {
    memory := valid
    encoded := by
      change EncodedByteList cleared.mem (callee.readReg64 .x0) input
      rw [calleeIn, ← ready.source]
      exact ready.encoding
    length := caller.lengthBound
    stackAligned := by change cleared.sp.toNat % 16 = 0; rw [ready.stack]; exact frameAligned
    stackAvailable := by
      change 128 ≤ cleared.sp.toNat
      rw [ready.stack]
      have heavy : 224 ≤ s.sp.toNat := caller.available
      rw [BitVec.toNat_sub]
      change 128 ≤ (2^64 - 96 + s.sp.toNat) % 2^64
      have lt := s.sp.isLt
      omega
    loaded := beforeCall.keeps_code caller.shaLoaded
    entry := rfl
    running := ready.live
    readValid := by
      intro p read _
      apply grants.read p 1
      rcases read with head | payload | frame | img
      · exact (caller.inputRead p (src ▸ valid.header_inside head)).2
      · exact (caller.inputRead p (src ▸ valid.payload_inside payload)).2
      · exact (caller.stackRead p (inNested p (stk ▸ frame))).2
      · exact (caller.shaRead p (image ▸ img)).2
    writeValid := by
      intro p hit _
      change tested.mem.canWrite p 1 = true
      rw [grants.write]
      rcases hit with dst | frame
      · exact (caller.outputWrite p (outputInside p dst)).2
      · exact (caller.stackWrite p (inNested p (stk ▸ frame))).2
    execute := fun p hit => caller.shaExecute p (image ▸ hit) }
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
    have same : rangeEvents (armKey os true) 0x2c 3 cleared =
        keyTestEvents (acceleratedKeyModelBase keyBase) (s.sp - 96#64) (s.readReg64 .x0) true := by
      simpa only [rangeEvents, guard_decode] using trace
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
