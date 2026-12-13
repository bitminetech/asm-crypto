import Proofs.HMACSHA256.X86AcceleratedKeyCall
import Proofs.HMACSHA256.X86KeyResources
import Proofs.HMACSHA256.X86ProfileRepeat

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_outside_delta caller_region_contains_offset)
open KeyProfile

def profileKeyFrameBytes (fast : Bool) : Nat := if fast then 200 else 568

def profileKeySpillOffset (fast : Bool) : Nat := profileKeyFrameBytes fast - 48

theorem profileKeySpillFits (fast : Bool) :
    profileKeySpillOffset fast + 48 ≤ profileKeyFrameBytes fast := by cases fast <;> decide

def profileKeyFrame (fast : Bool) (s : Cpu) : Region := stackRegion (s.regs.get .rsp) (profileKeyFrameBytes fast)

def profileSHAText (fast : Bool) (os : System) (base : Val) : Region :=
  ⟨relocatedKeyTarget os fast base, if fast then Crypto.X86_64.SHA.image.size else Crypto.X86_64.image.size⟩

def profileKeyText (fast : Bool) (os : System) (base : Val) : Region := ⟨base, (x86Key os fast).image.size⟩

def acceleratedKeyModelBase (base : Val) : Val := base - BitVec.ofInt 64 key.offset

theorem accelerated_key_model_base (base : Val) : routineAddress (acceleratedKeyModelBase base) key = base :=
  BitVec.sub_add_cancel _ _

def profileKeyScope (fast : Bool) (os : System) (base : Val) (s : Cpu) (extent : Nat) : BorrowScope where
  shared p := (keyInput s extent).Contains p ∨ (profileKeyText fast os base).Contains p ∨
    (profileSHAText fast os base).Contains p ∨ (keyReturn s).Contains p
  exclusive p := (profileKeyFrame fast s).Contains p ∨ (keyOutput s).Contains p

structure ProfileKeyCaller (fast : Bool) (os : System) (base : Val) (s : Cpu) (input : ByteList)
    (extent : Nat) (authority : Authority) : Prop where
  layout : input.WellFormed
  accessible : input.size ≤ extent
  sizeBound : input.size < 2^64
  lengthBound : input.bytes.size < 2^61
  encoded : EncodedByteList (byteView s.mem) (s.regs.get .rdi) input
  pc : s.rip = base
  live : s.ms = none
  direction : s.flags.df = false
  available : (profileKeyFrameBytes fast) ≤ (s.regs.get .rsp).toNat
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  inputAligned : (s.regs.get .rdi).toNat % 8 = 0
  outputAligned : (s.regs.get .rsi).toNat % 8 = 0
  inputValid : (keyInput s extent).Valid
  outputValid : (keyOutput s).Valid
  returnValid : (keyReturn s).Valid
  keyValid : (profileKeyText fast os base).Valid
  shaValid : (profileSHAText fast os base).Valid
  stackInput : (profileKeyFrame fast s).Disjoint (keyInput s extent)
  stackOutput : (profileKeyFrame fast s).Disjoint (keyOutput s)
  stackKey : (profileKeyFrame fast s).Disjoint (profileKeyText fast os base)
  stackSHA : (profileKeyFrame fast s).Disjoint (profileSHAText fast os base)
  outputInput : (keyOutput s).Disjoint (keyInput s extent)
  outputKey : (keyOutput s).Disjoint (profileKeyText fast os base)
  outputSHA : (keyOutput s).Disjoint (profileSHAText fast os base)
  returnOutput : (keyReturn s).Disjoint (keyOutput s)
  keyLoaded : (x86Key os fast).Loaded base s.mem.read
  shaBaseAligned : (relocatedKeyTarget os fast base).toNat % 16 = 0
  shaLoaded : if fast then Crypto.X86_64.SHA.ImageLoaded (relocatedKeyTarget os fast base) s
    else Crypto.X86_64.ImageLoaded (relocatedKeyTarget os fast base) s.mem
  keyExecute : ∀ p, (profileKeyText fast os base).Contains p → canonical p = true ∧ authority.executable p
  shaRead : ∀ p, (profileSHAText fast os base).Contains p →
    canonical p = true ∧ authority.readable p
  shaExecute : ∀ p, (profileSHAText fast os base).Contains p →
    canonical p = true ∧ authority.executable p
  inputRead : ∀ p, (keyInput s extent).Contains p → canonical p = true ∧ authority.readable p
  outputWrite : ∀ p, (keyOutput s).Contains p → canonical p = true ∧ authority.writable p
  stackRead : ∀ p, (profileKeyFrame fast s).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (profileKeyFrame fast s).Contains p → canonical p = true ∧ authority.writable p
  returnRead : ∀ p, (keyReturn s).Contains p → canonical p = true ∧ authority.readable p
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

def profileKeyAuthority (fast : Bool) (os : System) (base : Val) (s : Cpu) (extent : Nat) (original : Authority) : Authority :=
  let scope := profileKeyScope fast os base s extent
  ⟨fun p => original.readable p ∧ scope.protected p,
   fun p => original.writable p ∧ scope.exclusive p,
   fun p => original.executable p ∧ scope.protected p⟩

private theorem profile_size (fast : Bool) (os : System) : key.image.size = (x86Key os fast).image.size := by
  cases fast <;> cases os <;> decide +kernel

private theorem key_profile_base (fast : Bool) (os : System) (base : Val) :
    routineAddress base (x86Key os fast) = base := BitVec.add_zero _

private theorem setup_decode (fast : Bool) (os : System) : decodeRange (x86Key os fast) 0xe 5 = decodeRange key 0xe 5 := by
  cases fast <;> cases os <;> decide +kernel

private theorem test_decode (fast : Bool) (os : System) : decodeRange (x86Key os fast) 0x21 3 = decodeRange key 0x21 3 := by
  cases fast <;> cases os <;> decide +kernel

private theorem prologue_decode (fast : Bool) (os : System) : decodeRange (x86Key os fast) 0 7 = some (saveCode .key) := by
  cases fast <;> cases os <;> decide +kernel

private theorem zero_decode (fast : Bool) (os : System) : decodeAt (x86Key os fast) 0x1e = some storeWord := by
  cases fast <;> cases os <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem profile_key_preflight (fast : Bool) (os : System) (base : Val) (s : Cpu) (input : ByteList)
    (extent : Nat) (authority : Authority) (caller : ProfileKeyCaller fast os base s input extent authority) :
    let proofAuthority := profileKeyAuthority fast os base s extent authority
    let modelBase := acceleratedKeyModelBase base
    ∃ tested, ProfileRoutineSteps (x86Key os fast) base proofAuthority s (keyFrontEvents modelBase s) tested ∧
      (x86Key os fast).Loaded base tested.mem.read ∧
      tested.rip = (if 64 < input.bytes.size then base + 0x39#64 else base + 0x2b#64) ∧
      tested.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
      tested.regs.get .rbx = s.regs.get .rdi ∧ tested.regs.get .rbp = s.regs.get .rsi ∧
      tested.regs.get .rcx = BitVec.ofNat 64 input.bytes.size ∧ tested.ms = none ∧ tested.flags.df = false ∧
      tested.regs.get .rax = 0 ∧ EncodedByteList (byteView tested.mem) (s.regs.get .rdi) input ∧
      (∀ i : Fin 64, tested.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = 0#8) ∧
      (∀ p, ¬ (regionSlice (profileKeyFrame fast s) (profileKeySpillOffset fast) 48).Contains p → ¬(keyOutput s).Contains p →
        tested.mem.read p = s.mem.read p) ∧
      (∀ p, ¬(keyOutput s).Contains p → tested.mem.read p = (enteredFrame .key s).mem.read p) := by
  let modelBase := acceleratedKeyModelBase base
  let proofAuthority := profileKeyAuthority fast os base s extent authority
  let work := profileKeyFrame fast s
  let saves := regionSlice work (profileKeySpillOffset fast) 48
  let sp := s.regs.get .rsp
  let start := enteredFrame .key s
  let clear := keyClearState start
  let cleared := storeSteps clear 9
  let tested := keyTestState cleared
  let count := BitVec.ofNat 64 input.bytes.size
  have countBound : input.bytes.size < 2 ^ 64 := by have := caller.lengthBound; omega
  have valid : work.Valid := stackRegion_valid sp (profileKeyFrameBytes fast) caller.available
  have savesFit : (profileKeySpillOffset fast) + 48 ≤ work.bytes := profileKeySpillFits fast
  have savesValid := regionSlice_valid work (profileKeySpillOffset fast) 48 valid savesFit
  have insideSaves (p : Val) (hit : saves.Contains p) : work.Contains p :=
    regionSlice_inside work (profileKeySpillOffset fast) 48 valid savesFit p hit
  have saveBase : saves.base = savedBase s := by
    cases fast
    · exact congrArg Region.base (stackRegion_slice sp 568 520 48 (by decide))
    · exact congrArg Region.base (stackRegion_slice sp 200 152 48 (by decide))
  have startSP : start.regs.get .rsp = sp - 56#64 := by rw [entered_frame_stack, HmacRoutine.locals, BitVec.sub_sub]; rfl
  have actual := accelerated_key_model_base base
  have geom : routineAddress modelBase key = routineAddress base (x86Key os fast) :=
    actual.trans (key_profile_base fast os base).symm
  have entryPC : s.rip = routineAddress modelBase key := caller.pc.trans actual.symm
  have startPC : start.rip = routineAddress modelBase key + 0xe#64 := by rw [entered_frame_pc, entryPC]; rfl
  have startLive := (entered_frame_live .key s).trans caller.live
  have startDF := (entered_frame_direction .key s).trans caller.direction
  obtain ⟨clearDst, saveInput, saveOutput, clearCount, clearZero, clearStack, clearMem, clearDF, clearLive⟩ :=
    key_clear_arguments start
  have dst : clear.regs.get .rdi = s.regs.get .rsi :=
    clearDst.trans (entered_frame_register .key s .rsi (by decide))
  have clearPC : clear.rip = routineAddress modelBase key + 0x1e#64 := by
    change start.rip + 16#64 = _
    rw [startPC, BitVec.add_assoc]
    rfl
  have running : clear.ms = none := clearLive.trans startLive
  have forward : clear.flags.df = false := clearDF.trans startDF
  have entryKeeps (p : Val) (off : ¬ saves.Contains p) : clear.mem.read p = s.mem.read p := by
    have h := caller_outside_delta saves savesValid p off
    rw [saveBase] at h
    rw [clearMem]
    exact frame_saved_outside .key s p h
  have keyByte (i : Nat) (h : i < (x86Key os fast).image.size) :
      (profileKeyText fast os base).Contains (base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset (profileKeyText fast os base) caller.keyValid i h
  have text : KeyCodeRights modelBase proofAuthority := by
    intro i hi
    rw [actual]
    have hit := keyByte i (profile_size fast os ▸ hi)
    exact ⟨(caller.keyExecute _ hit).1, (caller.keyExecute _ hit).2, .inl (.inr (.inl hit))⟩
  have immutable (i : Nat) (hi : i < (x86Key os fast).image.size) :
      ¬ proofAuthority.writable (base + BitVec.ofNat 64 i) := by
    intro writes
    have hit := keyByte i hi
    exact writes.2.elim (fun h => caller.stackKey _ ⟨h, hit⟩) (fun h => caller.outputKey _ ⟨h, hit⟩)
  have codeFrame (i : Nat) (h : i < (x86Key os fast).image.size) :
      64 ≤ (base + BitVec.ofNat 64 i - clear.regs.get .rdi).toNat := by
    rw [dst]
    exact caller_outside_delta _ caller.outputValid _ (fun hit => caller.outputKey _ ⟨hit, keyByte i h⟩)
  have clearCode : (x86Key os fast).Loaded base clear.mem.read := by
    intro i h
    exact (entryKeeps _ (fun hit => caller.stackKey _ ⟨insideSaves _ hit, keyByte i h⟩)).trans (caller.keyLoaded i h)
  obtain ⟨endClear, clearedLive, zeros, clearPreserves⟩ := clear_key_block clear running forward clearCount clearZero
  have clearedPC : cleared.rip = routineAddress modelBase key + 0x21#64 := by rw [endClear, clearPC, BitVec.add_assoc]; rfl
  obtain ⟨clearedDF, clearedRegs⟩ := clear_key_registers clear running forward clearCount clearZero
  have srcPtr : cleared.regs.get .rbx = s.regs.get .rdi :=
    (clearedRegs _ (by decide) (by decide)).trans (saveInput.trans (entered_frame_register .key s .rdi (by decide)))
  have dstPtr : cleared.regs.get .rbp = s.regs.get .rsi :=
    (clearedRegs _ (by decide) (by decide)).trans (saveOutput.trans (entered_frame_register .key s .rsi (by decide)))
  have stk : cleared.regs.get .rsp = sp - 56#64 :=
    (clearedRegs _ (by decide) (by decide)).trans (clearStack.trans startSP)
  have cleaned (p : Val) (out : ¬ (keyOutput s).Contains p) : cleared.mem.read p = clear.mem.read p :=
    clearPreserves p (by rw [dst]; exact caller_outside_delta _ caller.outputValid p out)
  have source : EncodedByteList (byteView cleared.mem) (s.regs.get .rdi) input := by
    apply caller.encoded.preserved caller.layout caller.accessible caller.inputValid
    intro p insideInput
    exact congrArg (fun byte => some (none, byte))
      ((cleaned p (fun h => caller.outputInput p ⟨h, insideInput⟩)).trans
       (entryKeeps p (fun h => caller.stackInput p ⟨insideSaves p h, insideInput⟩)))
  have countAt : cleared.mem.readSize .q (cleared.regs.get .rbx + 16#64) = count := by
    rw [srcPtr, byteView_read64]
    exact source.count
  have testedRun := key_length_test cleared clearedLive
    (by rw [clearedPC, BitVec.add_assoc]; exact (text 0x39 (by decide +kernel)).1)
  have testedIP : tested.rip = if 64 < input.bytes.size then base + 0x39#64 else base + 0x2b#64 := by
    change (if 64 < (cleared.mem.readSize .q (cleared.regs.get .rbx + 16#64)).toNat
      then cleared.rip + 24#64 else cleared.rip + 10#64) = _
    rw [countAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countBound, clearedPC, actual]
    split <;> rw [BitVec.add_assoc] <;> rfl
  have testRegs (r : GPR) (other : r ≠ .rcx) : tested.regs.get r = cleared.regs.get r :=
    Regs.get_set_ne _ _ _ _ other.symm
  have testCode : (x86Key os fast).Loaded base tested.mem.read := by
    intro i h
    exact (clearPreserves _ (codeFrame i h)).trans (clearCode i h)
  have baseRead (off : Nat) (fits : off + 8 ≤ extent) (j : Nat) (hj : j < 8) :
      canonical (s.regs.get .rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
      proofAuthority.readable (s.regs.get .rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset _ caller.inputValid (off + j) (by change off + j < extent; omega)
    exact ⟨(caller.inputRead _ hit).1, (caller.inputRead _ hit).2, .inl (.inl hit)⟩
  have blockWrite (j : Nat) (hj : j < 64) :
      canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      proofAuthority.writable (s.regs.get .rsi + BitVec.ofNat 64 j) := by
    have hit := caller_region_contains_offset _ caller.outputValid j hj
    exact ⟨(caller.outputWrite _ hit).1, (caller.outputWrite _ hit).2, .inr hit⟩
  have saveWrite (j : Nat) (hj : j < 48) :
      canonical (savedBase s + BitVec.ofNat 64 j) = true ∧
      proofAuthority.writable (savedBase s + BitVec.ofNat 64 j) := by
    have hit : work.Contains (savedBase s + BitVec.ofNat 64 j) := by
      rw [← saveBase]
      exact insideSaves _ (caller_region_contains_offset saves savesValid j hj)
    exact ⟨(caller.stackWrite _ hit).1, (caller.stackWrite _ hit).2, .inl hit⟩
  have countRead : ∀ j < 8, canonical (cleared.regs.get .rbx + 16#64 + BitVec.ofNat 64 j) = true ∧
      proofAuthority.readable (cleared.regs.get .rbx + 16#64 + BitVec.ofNat 64 j) := by
    rw [srcPtr]
    exact baseRead 16 (by have := caller.layout.1; have := caller.layout.2.2.1; have := caller.accessible; omega)
  have proReady := frame_prologue_ready .key modelBase proofAuthority s entryPC caller.live caller.direction text saveWrite
  have pro := profile_ready_range_executes _ _ _ _ _ _ (key_profile_base fast os base) caller.keyLoaded immutable
    (proReady.rebind geom (profile_size fast os) (prologue_decode fast os))
  have entered : X86.run (saveCode .key) s = start := by
    have run := enter_frame .key s caller.live
    simpa only [runRange, prologue_decoded, Option.map_some, Option.some.injEq] using run
  rw [entered] at pro
  have setupReady := key_clear_setup_ready start startPC startLive startDF text
  have setupDecoder : decodeRange (x86Key os fast) 0xe 5 = some ((decodeRange key 0xe 5).getD []) := by
    rw [setup_decode, key_clear_setup_decoded, Option.getD_some]
  have stage := profile_ready_range_executes _ _ _ _ _ _ (key_profile_base fast os base) (pro.keeps_code caller.keyLoaded immutable)
    immutable (setupReady.rebind geom (profile_size fast os) setupDecoder)
  have setUp : X86.run ((decodeRange key 0xe 5).getD []) start = clear := by
    have run := key_clear_setup start startLive
    simpa only [runRange, key_clear_setup_decoded, Option.getD_some, Option.map_some, Option.some.injEq] using run
  rw [setUp] at stage
  have zero := profile_clear_fetched_observes clear (zero_decode fast os)
    (by rw [← profile_size]; decide +kernel) (clearPC.trans (by rw [actual])) clearCode immutable
    (by rw [clearPC]; exact fetch_rights text (by decide +kernel : 0x1e + 3 ≤ key.image.size))
    running forward clearCount clearZero (by rw [dst]; exact blockWrite)
  have testReady := key_length_ready cleared clearedPC clearedLive clearedDF text countRead
  have testDecoder : decodeRange (x86Key os fast) 0x21 3 = some ((decodeRange key 0x21 3).getD []) := by
    rw [test_decode, key_length_decoded, Option.getD_some]
  have throughClear := pro.append (stage.append zero)
  have lengthTest := profile_ready_range_executes _ _ _ _ _ _ (key_profile_base fast os base)
    (throughClear.keeps_code caller.keyLoaded immutable) immutable (testReady.rebind geom (profile_size fast os) testDecoder)
  have lengthRun : X86.run ((decodeRange key 0x21 3).getD []) cleared = tested := by
    simpa only [runRange, key_length_decoded, Option.getD_some, Option.map_some, Option.some.injEq] using testedRun
  rw [lengthRun] at lengthTest
  have proEvents : rangeEvents (saveCode .key) s = frameEnterEvents .key (routineAddress modelBase key) sp := by
    rw [frame_prologue_events _ _ caller.live, entryPC]
  have initEvents := key_init_events start startPC startLive
  have lengthEvents := key_test_events cleared clearedPC clearedLive
  rw [srcPtr] at lengthEvents
  simp only [key_clear_setup_decoded, key_length_decoded, Option.getD_some, start, cleared] at initEvents lengthEvents
  rw [proEvents] at pro
  rw [show rangeEvents ((decodeRange key 0xe 5).getD []) start = keyInitEvents modelBase from by
    simpa only [key_clear_setup_decoded, Option.getD_some] using initEvents] at stage
  rw [show rangeEvents ((decodeRange key 0x21 3).getD []) cleared = keyTestEvents modelBase (s.regs.get .rdi) from by
    simpa only [key_length_decoded, Option.getD_some] using lengthEvents] at lengthTest
  rw [clearPC, dst] at zero
  refine ⟨tested, ((pro.append stage).append zero).append lengthTest, testCode, testedIP,
    (testRegs _ (by decide)).trans stk, (testRegs _ (by decide)).trans srcPtr, (testRegs _ (by decide)).trans dstPtr,
    ?_, clearedLive, clearedDF, ?_, source, ?_, ?_, ?_⟩
  · change (keyTestState cleared).regs.get .rcx = _
    rw [keyTestState, Regs.get_set_same]
    exact countAt
  · rw [testRegs .rax (by decide), clearedRegs .rax (by decide) (by decide)]
    exact clearZero
  · intro i
    rw [← dst]
    exact zeros i
  · intro p offSave offOut
    exact (cleaned p offOut).trans (entryKeeps p offSave)
  · intro p offOut
    exact (cleaned p offOut).trans (congrArg (fun m : Mem => m.read p) clearMem)

abbrev acceleratedKeyFrame := profileKeyFrame true
abbrev acceleratedSHAText := profileSHAText true
abbrev acceleratedKeyText := profileKeyText true
abbrev acceleratedKeyScope := profileKeyScope true
abbrev AcceleratedKeyCaller := ProfileKeyCaller true
abbrev acceleratedKeyAuthority := profileKeyAuthority true
abbrev accelerated_key_preflight := profile_key_preflight true

end Crypto.HMACSHA256.X86_64
