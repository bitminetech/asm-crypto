import Proofs.HMACSHA256.X86FinishProfileReturn
import Proofs.HMACSHA256.X86ProfileRanges

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference FinishProfile
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

def profileFinishScope (fast : Bool) (os : System) (base : Val) (s : Cpu) (extent : Nat) : BorrowScope where
  shared p := (finishInput s extent).Contains p ∨ (finishKey s).Contains p ∨ (finishReturn s).Contains p ∨
    (profileFinishText fast os base).Contains p ∨ (finishSHAImage fast (x86SHATarget os fast base)).Contains p
  exclusive p := (profileFinishWorkspace fast s).Contains p ∨ (finishMac s).Contains p

def profileFinishAuthority (fast : Bool) (os : System) (base : Val) (s : Cpu) (extent : Nat)
    (original : Authority) : Authority :=
  let scope := profileFinishScope fast os base s extent
  ⟨fun p => original.readable p ∧ scope.protected p,
   fun p => original.writable p ∧ scope.exclusive p,
   fun p => original.executable p ∧ scope.protected p⟩

private theorem finish_size (fast : Bool) (os : System) : finish.image.size = (x86Finish os fast).image.size := by
  cases fast <;> cases os <;> decide +kernel

private def finishModelBase (base : Val) : Val := base - BitVec.ofInt 64 finish.offset

private theorem finish_model_base (base : Val) : routineAddress (finishModelBase base) finish = base :=
  BitVec.sub_add_cancel _ _

private theorem finish_profile_base (fast : Bool) (os : System) (base : Val) :
    routineAddress base (x86Finish os fast) = base := BitVec.add_zero _

private theorem RangeReady.relocate_last_call {old current : Routine} {oldBase base : Val}
    {authority : Authority} {off : Nat} {s : Cpu} (frontCode : List Instr) (a b : Val)
    (ready : RangeReady old oldBase authority off s (frontCode ++ [⟨.call (.rel a), 5⟩]))
    (address : routineAddress oldBase old = routineAddress base current)
    (imageLength : old.image.size = current.image.size)
    (decode : decodeRange current off (frontCode.length + 1) = some (frontCode ++ [⟨.call (.rel b), 5⟩])) :
    RangeReady current base authority off s (frontCode ++ [⟨.call (.rel b), 5⟩]) := by
  induction frontCode generalizing s off with
  | nil =>
    obtain ⟨pc, fits, _, positive, within, _, live, direction, rights, _⟩ := ready
    obtain ⟨head, _⟩ := decode_range_cons decode
    exact ⟨pc.trans (by rw [address]), fits, head, positive, imageLength ▸ within, .call b rfl,
      live, direction, rights, trivial⟩
  | cons i rest ih =>
    obtain ⟨pc, fits, _, positive, within, known, live, direction, rights, tail⟩ := ready
    obtain ⟨head, suffix⟩ := decode_range_cons decode
    exact ⟨pc.trans (by rw [address]), fits, head, positive, imageLength ▸ within, known, live, direction,
      rights, ih tail suffix⟩

private theorem ready_executes {fast os base authority off count s out ops}
    (loaded : (x86Finish os fast).Loaded base s.mem.read)
    (immutable : ∀ j < (x86Finish os fast).image.size, ¬ authority.writable (base + BitVec.ofNat 64 j))
    (decoded : decodeRange (x86Finish os fast) off count = some ops)
    (exec : runRange (x86Finish os fast) off count s = some out)
    (ready : RangeReady (x86Finish os fast) base authority off s ops) :
    ProfileRoutineSteps (x86Finish os fast) base authority s (rangeEvents ops s) out := by
  have result := profile_ready_range_executes _ _ authority off s ops (finish_profile_base fast os base) loaded immutable ready
  rw [runRange, decoded] at exec
  exact Option.some.inj exec ▸ result

private theorem profile_local_run {fast os base authority off count s out ops}
    (loaded : (x86Finish os fast).Loaded base s.mem.read)
    (immutable : ∀ j < (x86Finish os fast).image.size, ¬ authority.writable (base + BitVec.ofNat 64 j))
    (oldDecode : decodeRange finish off count = some ops)
    (decoded : decodeRange (x86Finish os fast) off count = some ops)
    (exec : runRange finish off count s = some out)
    (ready : RangeReady finish (finishModelBase base) authority off s ops) :
    ProfileRoutineSteps (x86Finish os fast) base authority s (rangeEvents ops s) out := by
  apply ready_executes loaded immutable decoded
  · simpa only [runRange, decoded, oldDecode] using exec
  · exact ready.rebind (by rw [finish_model_base, finish_profile_base]) (finish_size fast os) decoded

def finishInnerProfileCode (fast : Bool) (os : System) : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩,
   ⟨.lea .q .rsi { base := some .rsp, disp := 88#64 }, 5⟩, finishCallInstruction os fast .inner]

def finishOuterProfileCode (fast : Bool) (os : System) : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
   finishCallInstruction os fast .outer]

private theorem profile_finish_inner_ready {fast os base authority s}
    (ready : RangeReady finish (finishModelBase base) authority 0x11 s ((decodeRange finish 0x11 4).getD [])) :
    RangeReady (x86Finish os fast) base authority 0x11 s (finishInnerProfileCode fast os) := by
  unfold finishInnerProfileCode finishCallInstruction
  apply RangeReady.relocate_last_call (old := finish) (oldBase := finishModelBase base)
    [⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩,
      ⟨.lea .q .rsi {base := some .rsp, disp := 88#64}, 5⟩] 0xfffffffffffff00f#64 (BitVec.ofInt 64 (x86SHAOffset os fast - FinishCallSite.inner.offset - 5))
  · simpa only [finish_inner_call_decoded, Option.getD_some] using ready
  · rw [finish_model_base, finish_profile_base]
  · exact finish_size fast os
  · cases os <;> cases fast <;> decide +kernel

private theorem profile_finish_outer_ready {fast os base authority s}
    (ready : RangeReady finish (finishModelBase base) authority 0xa4 s ((decodeRange finish 0xa4 3).getD [])) :
    RangeReady (x86Finish os fast) base authority 0xa4 s (finishOuterProfileCode fast os) := by
  unfold finishOuterProfileCode finishCallInstruction
  apply RangeReady.relocate_last_call (old := finish) (oldBase := finishModelBase base)
    [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] (-4223#64) (BitVec.ofInt 64 (x86SHAOffset os fast - FinishCallSite.outer.offset - 5))
  · simpa only [finish_outer_call_decoded, Option.getD_some] using ready
  · rw [finish_model_base, finish_profile_base]
  · exact finish_size fast os
  · cases os <;> cases fast <;> decide +kernel


def finishAfterPrologue (s : Cpu) : Val := s.regs.get .rsp - 184#64

def finishProfileFront (fast : Bool) (os : System) (base : Val) (s : Cpu) : List Event :=
  frameEnterEvents .finish base (s.regs.get .rsp) ++
  staticEvents (base + 0x11#64) (finishInnerProfileCode fast os)
    [[], [], [], [⟨true, finishAfterPrologue s - 8#64, 8⟩]]

def finishProfileMiddle (fast : Bool) (os : System) (base : Val) (s : Cpu) : List Event :=
  ((finishHeaderEvents (finishModelBase base) (finishAfterPrologue s) ++ finishMaskEvents (finishModelBase base)) ++
    x86PadEvents true (base + 0x45#64) (s.regs.get .rsi) (finishAfterPrologue s) 8) ++
    staticEvents (base + 0xa4#64) (finishOuterProfileCode fast os)
      [[], [], [⟨true, finishAfterPrologue s - 8#64, 8⟩]]

def finishProfileTail (base : Val) (s : Cpu) : List Event :=
  frameReturnEvents .finish (base + 0xaf#64) (finishAfterPrologue s)

/-- The seven local decoded ranges surrounding the two checked nested calls. -/
structure ProfileFinishLocalSteps (fast : Bool) (os : System) (base : Val) (s after out : Cpu)
    (inner : ByteList) (key : HmacKeyBlock) (extent : Nat) (authority : Authority)
    (body : ProfileFinishBody fast os base (enteredFrame .finish s) after inner key extent authority) : Prop where
  enter : ProfileRoutineSteps (x86Finish os fast) base (profileFinishAuthority fast os base s extent authority)
    s (rangeEvents (saveCode .finish) s) (enteredFrame .finish s)
  innerCall : ProfileRoutineSteps (x86Finish os fast) base (profileFinishAuthority fast os base s extent authority)
    (enteredFrame .finish s) (rangeEvents (finishInnerProfileCode fast os) (enteredFrame .finish s))
    (profileInnerCall os fast base (enteredFrame .finish s))
  header : ProfileRoutineSteps (x86Finish os fast) base (profileFinishAuthority fast os base s extent authority)
    body.afterInner (rangeEvents ((decodeRange finish 0x21 3).getD []) body.afterInner) body.header
  mask : ProfileRoutineSteps (x86Finish os fast) base (profileFinishAuthority fast os base s extent authority)
    body.header (rangeEvents ((decodeRange finish 0x3b 1).getD []) body.header) body.mask
  pad : ProfileRoutineSteps (x86Finish os fast) base (profileFinishAuthority fast os base s extent authority)
    body.mask (rangeEvents (padCode true 8) body.mask) body.outerList
  outerCall : ProfileRoutineSteps (x86Finish os fast) base (profileFinishAuthority fast os base s extent authority)
    body.outerList (rangeEvents (finishOuterProfileCode fast os) body.outerList)
    (profileOuterCall os fast base body.outerList)
  exit : ProfileRoutineSteps (x86Finish os fast) base (profileFinishAuthority fast os base s extent authority)
    after (rangeEvents (returnCode 136#64 7) after) out
  frontPublic : (rangeEvents (saveCode .finish) s ++
    rangeEvents (finishInnerProfileCode fast os) (enteredFrame .finish s)) = finishProfileFront fast os base s
  middlePublic : (((rangeEvents ((decodeRange finish 0x21 3).getD []) body.afterInner ++
    rangeEvents ((decodeRange finish 0x3b 1).getD []) body.header) ++
    rangeEvents (padCode true 8) body.mask) ++
    rangeEvents (finishOuterProfileCode fast os) body.outerList) = finishProfileMiddle fast os base s
  tailPublic : rangeEvents (returnCode 136#64 7) after = finishProfileTail base s
  direction : out.flags.df = false

theorem profile_finish_local_steps {fast os base s inner key extent authority after out}
    (g : ProfileFinishCaller fast os base s inner key extent authority)
    (body : ProfileFinishBody fast os base (enteredFrame .finish s) after inner key extent authority)
    (midCode : (x86Finish os fast).Loaded base body.afterInner.mem.read)
    (afterCode : (x86Finish os fast).Loaded base after.mem.read)
    (epilogue : runRange finish 0xaf 8 after = some out)
    (returnCanonical : canonical (after.mem.readSize .q (after.regs.get .rsp + 184#64)) = true) :
    ProfileFinishLocalSteps fast os base s after out inner key extent authority body := by
  let proofAuthority := profileFinishAuthority fast os base s extent authority
  let modelBase := finishModelBase base
  let lower := finishSHAFrameBytes fast
  let sp := s.regs.get .rsp
  let whole := profileFinishWorkspace fast s
  let start := enteredFrame .finish s
  let saves := regionSlice whole (lower + 144) 48
  have valid : whole.Valid := stackRegion_valid _ _ g.available
  have inside (off n : Nat) (fits : off + n ≤ lower + 192) (j : Nat) (hj : j < n) :
      whole.Contains ((regionSlice whole off n).base + BitVec.ofNat 64 j) :=
    regionSlice_inside _ _ _ valid fits _ (caller_region_contains_offset _
      (regionSlice_valid _ _ _ valid fits) j hj)
  have fit (off n : Nat) (fits : off + n ≤ lower + 192) : (regionSlice whole off n).Valid :=
    regionSlice_valid _ _ _ valid fits
  have slice (off n : Nat) (fits : off ≤ lower + 192) :
      regionSlice whole off n = ⟨sp - BitVec.ofNat 64 (lower + 192 - off), n⟩ :=
    stackRegion_slice sp (lower + 192) off n fits
  have modelPC : routineAddress modelBase finish = base := finish_model_base _
  have savedBaseAt : saves.base = savedBase s := by
    change (regionSlice whole (lower + 144) 48).base = _
    rw [slice _ _ (by omega)]
    rw [show lower + 192 - (lower + 144) = 48 by omega]
    rfl
  have startSP : start.regs.get .rsp = sp - 184#64 := by
    rw [entered_frame_stack, HmacRoutine.locals, BitVec.sub_sub]
    rfl
  have startPC : start.rip = base + 0x11#64 := by rw [entered_frame_pc, g.pc]; rfl
  have startLive := (entered_frame_live .finish s).trans g.live
  have startKey := entered_frame_register .finish s .rsi (by decide)
  have code : FinishCodeRights modelBase proofAuthority := by
    intro j hj
    rw [finish_model_base]
    have contains := caller_region_contains_offset (profileFinishText fast os base) g.helperValid j
      (by change j < (x86Finish os fast).image.size; rw [← finish_size]; exact hj)
    exact ⟨(g.helperExecutable _ contains).2, (g.helperExecutable _ contains).1,
      .inl (.inr (.inr (.inr (.inl contains))))⟩
  have readonly (j : Nat) (hj : j < (x86Finish os fast).image.size) :
      ¬ proofAuthority.writable (base + BitVec.ofNat 64 j) := by
    have contains := caller_region_contains_offset (profileFinishText fast os base) g.helperValid j hj
    let p := base + BitVec.ofNat 64 j
    intro writes
    change authority.writable p ∧ (whole.Contains p ∨ (finishMac s).Contains p) at writes
    rcases writes.2 with stack | output
    · exact g.stackHelper p ⟨stack, contains⟩
    · exact g.macHelper p ⟨output, contains⟩
  have stackWrite (p : Val) (inside : whole.Contains p) :
      canonical p = true ∧ proofAuthority.writable p :=
    ⟨g.stackCanonical _ inside, g.stackWrite _ inside, .inl inside⟩
  have saveWrite (j : Nat) (hj : j < 48) :
      canonical (savedBase s + BitVec.ofNat 64 j) = true ∧ proofAuthority.writable (savedBase s + BitVec.ofNat 64 j) := by
    rw [← savedBaseAt]
    exact stackWrite _ (inside (lower + 144) 48 (by omega) j hj)
  have enter := profile_local_run g.helperLoaded readonly (prologue_decoded .finish)
    (by cases fast <;> cases os <;> decide +kernel) (enter_frame .finish s g.live)
    (frame_prologue_ready .finish modelBase proofAuthority s (by change s.rip = routineAddress modelBase finish; rw [modelPC]; exact g.pc) g.live g.direction code saveWrite)
  have callSlot (t : Cpu) (same : t.regs.get .rsp = start.regs.get .rsp) :
      (regionSlice whole lower 8).base = t.regs.get .rsp - 8#64 := by
    rw [same, startSP, BitVec.sub_sub, slice _ _ (by omega)]
    rw [show lower + 192 - lower = 192 by omega]
    rfl
  have callWrite (t : Cpu) (same : t.regs.get .rsp = start.regs.get .rsp) (j : Nat) (hj : j < 8) :
      canonical (t.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧
      proofAuthority.writable (t.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) := by
    rw [← callSlot t same]
    exact stackWrite _ (inside lower 8 (by omega) j hj)
  have startDF := (entered_frame_direction .finish s).trans g.direction
  have invokeInner := ready_executes (enter.keeps_code g.helperLoaded readonly) readonly
    (show decodeRange (x86Finish os fast) 0x11 4 = some (finishInnerProfileCode fast os) by
      cases fast <;> cases os <;> decide +kernel) body.innerCall
    (profile_finish_inner_ready (finish_inner_setup_ready start
      (by rw [modelPC]; exact startPC) startLive startDF code (callWrite start rfl)))
  have afterInnerLive := body.innerResult.live
  have afterInnerDF : body.afterInner.flags.df = false :=
    (congrArg (fun p => p.2.2.2.2) body.innerResult.platform).trans startDF
  have headerBase : (regionSlice whole (lower + 8) 24).base = body.afterInner.regs.get .rsp := by
    rw [body.afterInnerSP, startSP, slice _ _ (by omega)]
    rw [show lower + 192 - (lower + 8) = 184 by omega]
  have headerWrite (j : Nat) (hj : j < 24) :
      canonical (body.afterInner.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      proofAuthority.writable (body.afterInner.regs.get .rsp + BitVec.ofNat 64 j) := by
    rw [← headerBase]
    exact stackWrite _ (inside (lower + 8) 24 (by omega) j hj)
  have header := profile_local_run midCode readonly finish_header_decoded
    (by cases fast <;> cases os <;> decide +kernel) body.writeHeader (by
      have rights := finish_header_ready body.afterInner (by rw [modelPC]; exact body.innerReturn)
        afterInnerLive afterInnerDF code headerWrite
      simpa only [finish_header_decoded, Option.getD_some] using rights)
  have headerEq := Option.some.inj (body.writeHeader.symm.trans (finish_header _ afterInnerLive))
  have headerPC : body.header.rip = base + 0x3b#64 := by
    rw [headerEq]
    change body.afterInner.rip + 26#64 = _
    rw [body.innerReturn, BitVec.add_assoc]
    rfl
  have headerLive : body.header.ms = none := by rw [headerEq]; exact afterInnerLive
  have headerDF : body.header.flags.df = false := by rw [headerEq]; exact afterInnerDF
  have loadMask := profile_local_run (header.keeps_code midCode readonly) readonly opad_mask_decoded
    (by cases fast <;> cases os <;> decide +kernel) body.preparePad (by
      have allowed := finish_mask_ready body.header (by rw [modelPC]; exact headerPC)
        headerLive headerDF code
      simpa only [opad_mask_decoded, Option.getD_some] using allowed)
  have exactMask : runRange finish 0x3b 1 body.header = some (outerMaskState body.header) := by
    simp only [runRange, opad_mask_decoded, Option.map_some, X86.run, List.foldl_cons, List.foldl_nil,
      mov_mask _ _ headerLive, outerMaskState]
  have maskEq := Option.some.inj (body.preparePad.symm.trans exactMask)
  have maskPC : body.mask.rip = base + 0x45#64 := by
    rw [maskEq]
    change body.header.rip + 10#64 = _
    rw [headerPC, BitVec.add_assoc]
    rfl
  have maskLive : body.mask.ms = none := by rw [maskEq]; exact headerLive
  have maskDF : body.mask.flags.df = false := by rw [maskEq]; exact headerDF
  have maskRSP : body.mask.regs.get .rsp = start.regs.get .rsp := by
    rw [maskEq, headerEq]
    simp (config := {decide := true}) only [outerMaskState, Regs.get_set_ne, body.afterInnerSP, start]
  have maskKey : body.mask.regs.get .rbx = start.regs.get .rsi := by
    rw [maskEq, headerEq]
    simp (config := {decide := true}) only [outerMaskState, Regs.get_set_ne]
    exact (body.innerResult.saved ⟨0, by decide⟩).trans (inner_call_registers start).2.2.1
  have maskDst : padDestination body.mask true = (regionSlice whole (lower + 32) 64).base := by
    change body.mask.regs.get .rsp + 24#64 = _
    rw [maskRSP, startSP, slice _ _ (by omega)]
    rw [show lower + 192 - (lower + 32) = 160 by omega]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have apart (j : Fin 64) : 64 ≤
      (body.mask.regs.get (sourceReg true) + BitVec.ofNat 64 j.val - padDestination body.mask true).toNat := by
    change 64 ≤ (body.mask.regs.get .rbx + BitVec.ofNat 64 j.val - padDestination body.mask true).toNat
    rw [maskKey, startKey, maskDst]
    apply caller_outside_delta _ (fit (lower + 32) 64 (by omega))
    intro hit
    apply g.stackKey _
    exact ⟨regionSlice_inside _ _ _ valid (by change lower + 32 + 64 ≤ lower + 192; omega) _ hit,
      caller_region_contains_offset (finishKey s) g.keyValid j.val j.isLt⟩
  have padRead (j : Nat) (hj : j < 64) :
      canonical (body.mask.regs.get (sourceReg true) + BitVec.ofNat 64 j) = true ∧
      proofAuthority.readable (body.mask.regs.get (sourceReg true) + BitVec.ofNat 64 j) := by
    change canonical (body.mask.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      proofAuthority.readable (body.mask.regs.get .rbx + BitVec.ofNat 64 j)
    rw [maskKey, startKey]
    have hit := caller_region_contains_offset (finishKey s) g.keyValid j hj
    exact ⟨g.keyCanonical _ hit, g.keyRead _ hit, .inl (.inr (.inl hit))⟩
  have padWrite (j : Nat) (hj : j < 64) :
      canonical (padDestination body.mask true + BitVec.ofNat 64 j) = true ∧
      proofAuthority.writable (padDestination body.mask true + BitVec.ofNat 64 j) := by
    rw [maskDst]
    exact stackWrite _ (inside (lower + 32) 64 (by omega) j hj)
  have padded := profile_local_run (loadMask.keeps_code (header.keeps_code midCode readonly) readonly) readonly
    finish_pad_decoded (by cases fast <;> cases os <;> decide +kernel) body.writePad
    (pad_range_ready true modelBase body.mask proofAuthority maskLive maskDF apart
      (by change body.mask.rip = routineAddress modelBase finish + 0x45#64; rw [modelPC]; exact maskPC) code padRead padWrite)
  have padResult : X86.run (padCode true 8) body.mask = body.outerList := by
    simpa only [runRange, finish_pad_decoded, Option.map_some, Option.some.injEq] using body.writePad
  have result := pad_run_prefix body.mask true 8 maskLive (by decide) apart
  rw [padResult] at result
  have outerPC : body.outerList.rip = base + 0xa4#64 := by
    rw [result.pc, maskPC, BitVec.add_assoc]
    rfl
  have outerDF := result.direction.trans maskDF
  have invokeOuter := ready_executes
    (padded.keeps_code (loadMask.keeps_code (header.keeps_code midCode readonly) readonly) readonly) readonly
    (show decodeRange (x86Finish os fast) 0xa4 3 = some (finishOuterProfileCode fast os) by
      cases fast <;> cases os <;> decide +kernel) body.outerCall
    (profile_finish_outer_ready (finish_outer_setup_ready body.outerList
      (by rw [modelPC]; exact outerPC) result.live outerDF code
      (callWrite body.outerList body.outerListSP)))
  have afterDF : after.flags.df = false :=
    (congrArg (fun p => p.2.2.2.2) body.outerResult.platform).trans outerDF
  have saveAt : after.regs.get .rsp + 136#64 = savedBase s := by
    rw [body.sp, entered_frame_stack, HmacRoutine.locals, BitVec.sub_add_cancel]
    rfl
  have returnRead (j : Nat) (hj : j < 56) :
      canonical (after.regs.get .rsp + 136#64 + BitVec.ofNat 64 j) = true ∧
      proofAuthority.readable (after.regs.get .rsp + 136#64 + BitVec.ofNat 64 j) := by
    rw [saveAt]
    by_cases inFrame : j < 48
    · rw [← savedBaseAt]
      have hit := inside (lower + 144) 48 (by omega) j inFrame
      exact ⟨g.stackCanonical _ hit, g.stackRead _ hit, .inr (.inl hit)⟩
    · have address : savedBase s + BitVec.ofNat 64 j = sp + BitVec.ofNat 64 (j - 48) := by
        have sum : j = 48 + (j - 48) := by omega
        nth_rw 1 [sum]
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact congrArg (· + BitVec.ofNat 64 (j - 48)) (BitVec.sub_add_cancel _ _)
      rw [address]
      have hit := caller_region_contains_offset (finishReturn s) g.returnValid (j - 48) (by change j - 48 < 8; omega)
      exact ⟨(g.returnRead _ hit).2, (g.returnRead _ hit).1, .inl (.inr (.inr (.inl hit)))⟩
  have leave := profile_local_run afterCode readonly (epilogue_decoded .finish)
    (by cases fast <;> cases os <;> decide +kernel) epilogue
    (frame_epilogue_ready .finish modelBase proofAuthority after (by change after.rip = routineAddress modelBase finish + 0xaf#64; rw [modelPC]; exact body.outerReturn)
      body.outerResult.live afterDF code returnRead)
  have retAddr := returnCanonical
  have outEq : out = restoredState after 136#64 7 :=
    Option.some.inj (epilogue.symm.trans ((returns after body.outerResult.live).2.2 retAddr))
  refine ⟨enter, invokeInner, ?_, ?_, padded, invokeOuter, leave, ?_, ?_, ?_, ?_⟩
  · simpa only [finish_header_decoded, Option.getD_some] using header
  · simpa only [opad_mask_decoded, Option.getD_some] using loadMask
  · have entered := frame_prologue_events .finish s g.live
    rw [g.pc] at entered
    change rangeEvents (saveCode .finish) s ++ rangeEvents (finishInnerProfileCode fast os) start = _
    rw [entered]
    have call : rangeEvents (finishInnerProfileCode fast os) start =
        staticEvents (base + 0x11#64) (finishInnerProfileCode fast os)
          [[], [], [], [⟨true, finishAfterPrologue s - 8#64, 8⟩]] := by
      have startAlive : start.ms = none := startLive
      have stackAt : start.regs.get .rsp = finishAfterPrologue s := startSP
      simp only [finishInnerProfileCode, finishCallInstruction, staticEvents, rangeEvents,
        rangeAddresses, move_reg, lea_stack, startAlive, localAccesses, dataAccesses, operandAccess,
        List.append_nil, List.nil_append, startPC,
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rsp),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ .rsp), stackAt]
      rfl
    rw [call]
    rfl
  · have writes := finish_header_events body.afterInner (by rw [modelPC]; exact body.innerReturn) afterInnerLive
    have constMask := finish_mask_events body.header (by rw [modelPC]; exact headerPC)
    have pad := (pad_code_facts true 8 body.mask maskLive maskDF (by decide) apart).2.2
    change rangeEvents (padCode true 8) body.mask =
      x86PadEvents true body.mask.rip (body.mask.regs.get .rbx) (body.mask.regs.get .rsp) 8 at pad
    rw [maskPC, maskKey, startKey, maskRSP, startSP] at pad
    have outerStack : body.outerList.regs.get .rsp = finishAfterPrologue s :=
      body.outerListSP.trans startSP
    have call : rangeEvents (finishOuterProfileCode fast os) body.outerList =
        staticEvents (base + 0xa4#64) (finishOuterProfileCode fast os)
          [[], [], [⟨true, finishAfterPrologue s - 8#64, 8⟩]] := by
      simp only [finishOuterProfileCode, finishCallInstruction, staticEvents, rangeEvents, rangeAddresses,
        move_reg, result.live, localAccesses, dataAccesses, operandAccess, List.append_nil, List.nil_append,
        outerPC, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rsp),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp), outerStack]
      rfl
    rw [writes, constMask, pad, call, body.afterInnerSP]
    change _ = finishProfileMiddle fast os base s
    rw [show (enteredFrame .finish s).regs.get .rsp = finishAfterPrologue s from startSP]
    rfl
  · have exit := frame_return_events .finish after body.outerResult.live
    rw [body.outerReturn, body.sp, startSP] at exit
    exact exit
  · rw [outEq, restored_direction]
    exact afterDF

end Crypto.HMACSHA256.X86_64
