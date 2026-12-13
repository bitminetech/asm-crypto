import Proofs.HMACSHA256.X86AcceleratedKeyReturn

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open KeyProfile

private theorem copy_setup_decode (fast : Bool) (os : System) :
    decodeRange (x86Key os fast) 0x2b 3 = decodeRange key 0x2b 3 := by cases fast <;> cases os <;> decide +kernel

private theorem copy_iter_decode (fast : Bool) (os : System) :
    decodeAt (x86Key os fast) 0x35 = some copyByte := by cases fast <;> cases os <;> decide +kernel

private theorem copy_jump_decode (fast : Bool) (os : System) :
    decodeRange (x86Key os fast) 0x37 1 = some [⟨.jmp (.rel 11#64), 2⟩] := by cases fast <;> cases os <;> decide +kernel

def acceleratedKeyShortEvents (base : Val) (s : Cpu) (input : ByteList) : List Event :=
  let model := acceleratedKeyModelBase base
  keyFrontEvents model s ++ keyCopySetupEvents model (s.regs.get .rdi) ++
    copyEvents (base + 0x35#64) (s.regs.get .rdi + BitVec.ofNat 64 input.offset) (s.regs.get .rsi)
      input.bytes.size ++ keyCopyExitEvents model ++
    frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5400000 in
theorem profile_key_short_first_return (fast : Bool) (os : System) (base : Val) (s : Cpu) (input : ByteList)
    (extent : Nat) (authority : Authority) (caller : ProfileKeyCaller fast os base s input extent authority)
    (short : input.bytes.size ≤ 64) :
    ∃ out, ProfileRoutineSteps (x86Key os fast) base (profileKeyAuthority fast os base s extent authority)
      s (acceleratedKeyShortEvents base s input) out ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.ms = none ∧ out.flags.df = s.flags.df ∧ out.regs.get .rax = 0 ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      (∀ i : Fin 64, out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = (hmacKey input)[i.val].toBitVec) ∧
      (∀ p, ¬ (profileKeyFrame fast s).Contains p → ¬ (keyOutput s).Contains p → out.mem.read p = s.mem.read p) := by
  let model := acceleratedKeyModelBase base
  let auth := profileKeyAuthority fast os base s extent authority
  obtain ⟨tested, front, testCode, testPC, testSP, testSrc, testDst, count, live, df, testStatus, source,
    zeros, preFrame, preSpill⟩ := profile_key_preflight fast os base s input extent authority caller
  let ready := keyCopyState tested
  let copied := copySteps ready (input.bytes.size + 1)
  let after := { copied with rip := copied.rip + 13#64 }
  have actual := accelerated_key_model_base base
  have profileBase : routineAddress base (x86Key os fast) = base := BitVec.add_zero _
  have geometry : routineAddress model key = routineAddress base (x86Key os fast) := actual.trans profileBase.symm
  have sizeEq : key.image.size = (x86Key os fast).image.size := by cases fast <;> cases os <;> decide +kernel
  have keyByte (i : Nat) (h : i < (x86Key os fast).image.size) :
      (profileKeyText fast os base).Contains (base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ caller.keyValid i h
  have text : KeyCodeRights model auth := by
    intro i hi
    rw [actual]
    have hit := keyByte i (sizeEq ▸ hi)
    exact ⟨(caller.keyExecute _ hit).1, (caller.keyExecute _ hit).2, .inl (.inr (.inl hit))⟩
  have immutable (i : Nat) (hi : i < (x86Key os fast).image.size) :
      ¬ auth.writable (base + BitVec.ofNat 64 i) := by
    intro writes
    have hit := keyByte i hi
    exact writes.2.elim (fun h => caller.stackKey _ ⟨h, hit⟩) (fun h => caller.outputKey _ ⟨h, hit⟩)
  have testAt : tested.rip = routineAddress model key + 0x2b#64 := by
    rw [actual]
    simpa only [if_neg (Nat.not_lt.mpr short)] using testPC
  have readyPC : ready.rip = routineAddress model key + 0x35#64 := by
    change tested.rip + 10#64 = _
    rw [testAt, BitVec.add_assoc]
    rfl
  have dst : ready.regs.get .rdi = s.regs.get .rsi := by
    simp only [ready, keyCopyState, Regs.get_set_same, testDst]
  have offset : tested.mem.readSize .q (tested.regs.get .rbx + 8#64) = BitVec.ofNat 64 input.offset := by
    rw [testSrc, byteView_read64]
    exact source.offset
  have src : ready.regs.get .rsi = s.regs.get .rdi + BitVec.ofNat 64 input.offset := by
    have address : ready.regs.get .rsi =
        tested.mem.readSize .q (tested.regs.get .rbx + 8#64) + tested.regs.get .rbx := by
      simp (config := {decide := true}) only [ready, keyCopyState, Regs.get_set_ne, Regs.get_set_same]
    rw [address, offset, testSrc]
    exact BitVec.add_comm _ _
  have rcx : ready.regs.get .rcx = BitVec.ofNat 64 input.bytes.size := by
    simpa (config := {decide := true}) only [ready, keyCopyState, Regs.get_set_ne] using count
  have payload (i : Nat) (hi : i < input.bytes.size) :
      (keyInput s extent).Contains (s.regs.get .rdi + BitVec.ofNat 64 (input.offset + i)) :=
    caller_region_contains_offset _ caller.inputValid _ (by
      change input.offset + i < extent
      have a := caller.layout.2.2.1
      have b := caller.layout.2.2.2
      have c := caller.accessible
      omega)
  have apart (i : Nat) (hi : i < input.bytes.size) :
      input.bytes.size ≤ (ready.regs.get .rsi + BitVec.ofNat 64 i - ready.regs.get .rdi).toNat := by
    rw [src, dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact short.trans (caller_outside_delta _ caller.outputValid _ (fun h => caller.outputInput _ ⟨h,payload i hi⟩))
  have bound : input.bytes.size < 2^64 := by omega
  obtain ⟨next, copyLive, flags, copiedBytes, frame⟩ := copy_done ready input.bytes.size live df rcx bound apart
  have copyPC : copied.rip = routineAddress model key + 0x37#64 := by
    rw [next, readyPC, BitVec.add_assoc]
    rfl
  have returnPC : after.rip = base + 0x44#64 := by
    change copied.rip + 13#64 = _
    rw [copyPC, actual, BitVec.add_assoc]
    rfl
  have beforeStack : ready.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    simpa (config := {decide := true}) only [ready, keyCopyState, Regs.get_set_ne] using testSP
  have copySP := copy_done_register ready input.bytes.size live df rcx bound apart
    .rsp (by decide) (by decide) (by decide)
  have finalDirection : after.flags.df = false := by
    change copied.flags.df = false
    rw [flags]
    exact df
  have status : after.regs.get .rax = 0 := by
    change (copySteps ready (input.bytes.size + 1)).regs.get .rax = 0
    rw [copy_done_register ready input.bytes.size live df rcx bound apart .rax (by decide) (by decide) (by decide)]
    simpa (config := {decide := true}) only [ready, keyCopyState, Regs.get_set_ne] using testStatus
  have readOffset (j : Nat) (hj : j < 8) :
      canonical (tested.regs.get .rbx + 8#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (tested.regs.get .rbx + 8#64 + BitVec.ofNat 64 j) := by
    rw [testSrc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fit : 16 ≤ extent := by
      have a := caller.layout.1
      have b := caller.layout.2.2.1
      have c := caller.accessible
      omega
    have hit := caller_region_contains_offset _ caller.inputValid (8 + j) (by change 8 + j < extent; omega)
    exact ⟨(caller.inputRead _ hit).1, (caller.inputRead _ hit).2, .inl (.inl hit)⟩
  have setupDecode : decodeRange (x86Key os fast) 0x2b 3 = some ((decodeRange key 0x2b 3).getD []) := by
    rw [copy_setup_decode, short_setup_decoded, Option.getD_some]
  have setupReady := key_copy_setup_ready tested testAt live df text readOffset
  have setup := profile_ready_range_executes _ _ _ _ _ _ profileBase testCode immutable
    (setupReady.rebind geometry sizeEq setupDecode)
  have setupRun : X86.run ((decodeRange key 0x2b 3).getD []) tested = ready := by
    simpa only [runRange, short_setup_decoded, Option.getD_some, Option.map_some, Option.some.injEq] using
      key_copy_setup tested live
  rw [setupRun] at setup
  have readByte (j : Nat) (hj : j < input.bytes.size) :
      canonical (ready.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      auth.readable (ready.regs.get .rsi + BitVec.ofNat 64 j) := by
    rw [src, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := payload j hj
    exact ⟨(caller.inputRead _ hit).1, (caller.inputRead _ hit).2, .inl (.inl hit)⟩
  have writeByte (j : Nat) (hj : j < input.bytes.size) :
      canonical (ready.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      auth.writable (ready.regs.get .rdi + BitVec.ofNat 64 j) := by
    rw [dst]
    have hit := caller_region_contains_offset _ caller.outputValid j (by change j < 64; omega)
    exact ⟨(caller.outputWrite _ hit).1, (caller.outputWrite _ hit).2, .inr hit⟩
  have moved := profile_copy_fetched_observes ready (copy_iter_decode fast os)
    ⟨by decide, by rw [← sizeEq]; decide +kernel⟩ (readyPC.trans (by rw [actual]))
    (setup.keeps_code testCode immutable) immutable
    (by rw [readyPC]; exact fetch_rights text (by decide +kernel : 0x35 + 2 ≤ key.image.size))
    live df rcx bound apart readByte writeByte
  have setupCopy := setup.append moved
  have jump := profile_ready_range_executes _ _ _ _ _ _ profileBase (setupCopy.keeps_code testCode immutable) immutable
    ((key_copy_exit_ready copied copyPC copyLive finalDirection text).rebind geometry sizeEq (copy_jump_decode fast os))
  have jumpRun : X86.run [⟨.jmp (.rel 11#64), 2⟩] copied = after := by
    simpa only [runRange, key_copy_exit_decoded, Option.map_some, Option.some.injEq] using
      key_copy_exit copied copyLive (by rw [show copied.rip + 13#64 = base + 0x44#64 from returnPC, ← actual]; exact (text 0x44 (by decide +kernel)).1)
  rw [jumpRun] at jump
  have bodyFrame (p : Val) (outside : ¬ (keyOutput s).Contains p) : after.mem.read p = tested.mem.read p :=
    frame p (by rw [dst]; exact short.trans (caller_outside_delta _ caller.outputValid p outside))
  have saveValid (p : Val) (hit : (regionSlice (profileKeyFrame fast s) (profileKeySpillOffset fast) 48).Contains p) :
      (profileKeyFrame fast s).Contains p :=
    regionSlice_inside _ (profileKeySpillOffset fast) 48 (stackRegion_valid _ _ caller.available) (profileKeySpillFits fast) p hit
  have kept (p : Val) (offStack : ¬ (profileKeyFrame fast s).Contains p) (offOutput : ¬ (keyOutput s).Contains p) :
      after.mem.read p = s.mem.read p :=
    (bodyFrame p offOutput).trans (preFrame p (fun h => offStack (saveValid p h)) offOutput)
  have spill (p : Val) (hit : (regionSlice (profileKeyFrame fast s) (profileKeySpillOffset fast) 48).Contains p) :
      after.mem.read p = (enteredFrame .key s).mem.read p := by
    have outside : ¬ (keyOutput s).Contains p := fun h => caller.stackOutput p ⟨saveValid p hit, h⟩
    exact (bodyFrame p outside).trans (preSpill p outside)
  obtain ⟨out, tail, finalSP, finalPC, finalLive, finalDF, finalStatus, regs, memory⟩ :=
    profile_key_return fast os base s after input extent authority caller returnPC (copySP.trans beforeStack)
      copyLive finalDirection status ((setupCopy.append jump).keeps_code testCode immutable) spill kept
  have setupEvents := key_copy_setup_events tested testAt live
  rw [testSrc] at setupEvents
  have setupTrace : rangeEvents ((decodeRange key 0x2b 3).getD []) tested = keyCopySetupEvents model (s.regs.get .rdi) := by
    simpa only [short_setup_decoded, Option.getD_some] using setupEvents
  rw [setupTrace] at setup
  have jumpEvents := key_copy_exit_events copied copyPC
  rw [jumpEvents] at jump
  rw [readyPC, actual, src, dst] at moved
  refine ⟨out, ((((front.append setup).append moved).append jump).append tail), finalSP, finalPC, finalLive,
    finalDF, finalStatus, regs, ?_, fun p offStack offOut => by rw [memory]; exact kept p offStack offOut⟩
  intro i
  have packed : (hmacKey input)[i.val] = (EthLib.Base.packBytes (hmacKey input))[i.val]! := by
    rw [getElem!_pos _ _ (by change i.val < (hmacKey input).toArray.size; rw [(hmacKey input).size_toArray]; exact i.isLt)]
    rfl
  rw [packed, hmacKey_short_byte input short i, memory]
  by_cases frontByte : i.val < input.bytes.size
  · rw [if_pos frontByte, ← dst, copiedBytes _ frontByte, src, BitVec.add_assoc, ← BitVec.ofNat_add, ← byteView_read]
    exact source.bytes ⟨i.val, frontByte⟩
  · rw [if_neg frontByte, ← dst, frame]
    · rw [dst]
      exact zeros i
    · rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      omega

abbrev accelerated_key_short_first_return := profile_key_short_first_return true

end Crypto.HMACSHA256.X86_64
