import Proofs.HKDFSHA256.ARM64ExtractCall
import Proofs.HMACSHA256.ARM64EntryProfileSchedule

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Reference Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid stackRegion stackRegion_valid frame_base_end)
open Crypto.HMACSHA256.ARM64
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def profileExtractScope (fast : Bool) (os : System) (base : Addr) (s : Arm64.State)
    (sn mn capacity : Nat) : BorrowScope where
  shared p := (profileEntryScope fast os base (extractCallee base s) sn mn capacity).shared p ∨
    (extractCodeRegion base).Contains p
  exclusive p := (profileEntryScope fast os base (extractCallee base s) sn mn capacity).exclusive p ∨
    (extractFrame s).Contains p

structure ProfileExtractCaller (fast : Bool) (os : System) (base : Addr) (s : Arm64.State)
    (salt ikm : ByteList) (sn mn capacity : Nat) (authority : Authority) : Prop where
  pc : s.pc = routineAddress base extract
  running : s.status = .Running
  stackAligned : s.sp.toNat % 16 = 0
  stackAvailable : profileEntryFrameBytes fast + 16 ≤ s.sp.toNat
  readFirst : s.mem.canRead (extractStack s) 8 = true
  readSecond : s.mem.canRead (extractStack s + 8#64) 8 = true
  writeFirst : s.mem.canWrite (extractStack s) 8 = true
  writeSecond : s.mem.canWrite (extractStack s + 8#64) 8 = true
  code : (extractProgram base).CodeLoaded s.mem
  textValid : (extractCodeRegion base).Valid
  textExecute : ∀ p, (extractCodeRegion base).Contains p → authority.executable p
  frameRead : ∀ p, (extractFrame s).Contains p → authority.readable p
  frameWrite : ∀ p, (extractFrame s).Contains p → authority.writable p
  textFrame : (extractCodeRegion base).Disjoint (extractFrame s)
  nestedText : ∀ p, (extractCodeRegion base).Contains p →
    ¬ (profileEntryScope fast os base (extractCallee base s) sn mn capacity).exclusive p
  frameText : ∀ p, (extractFrame s).Contains p → ¬ profileEntryLinked fast os base p
  saltAway : (extractFrame s).Disjoint (entryKeyInput (extractCallee base s) sn)
  ikmAway : (extractFrame s).Disjoint (entryMessage (extractCallee base s) mn)
  scratchAway : (extractFrame s).Disjoint (entryScratch (extractCallee base s) capacity)
  outputAway : (extractFrame s).Disjoint (entryMac (extractCallee base s))
  callee : ProfileEntryCaller fast os base (extractCallee base s) salt ikm sn mn capacity authority

structure ProfileExtractResult (fast : Bool) (base : Addr) (s out : Arm64.State)
    (salt ikm : ByteList) (capacity : Nat) (scope : BorrowScope) : Prop where
  status : out.readReg64 .x0 = BitVec.ofNat 64 (hkdfExtract salt ikm capacity).status
  sp : out.sp = s.sp
  link : out.pc = s.readReg64 .lr
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : FinishPlatform s out
  smallFrame : capacity < hmacScratchRequired ikm →
    ∀ p, scope.protected p → ¬ (extractFrame s).Contains p →
      ¬ (entrySaved (extractCallee base s)).Contains p → out.mem.cells p = s.mem.cells p
  prk : hmacScratchRequired ikm ≤ capacity →
    memoryBytes32 out.mem (s.readReg64 .x3) =
      (EthLib.Cryptography.Hash.Hmac.hmac32 salt.bytes ikm.bytes).map UInt8.toBitVec
  scratch : hmacScratchRequired ikm ≤ capacity →
    EncodedByteList out.mem (s.readReg64 .x2 + 8#64) (hmacInner ikm (hmacKey salt) capacity)
  frame : ∀ p, scope.protected p → ¬ (extractFrame s).Contains p →
    ¬ (profileEntryFrame fast (extractCallee base s)).Contains p →
    ¬ (⟨s.readReg64 .x2 + 8#64, 88 + ikm.bytes.size⟩ : Region).Contains p →
    ¬ (entryMac s).Contains p → out.mem.cells p = s.mem.cells p


private theorem local_access {fast os base s sn mn capacity}
    (textValid : (extractCodeRegion base).Valid) (frameValid : (extractFrame s).Valid)
    (e : InstructionObservation) (site : Nat) (siteFits : site + 4 ≤ extract.image.size)
    (pc : e.pc = routineAddress base extract + BitVec.ofNat 64 site)
    (data : ∀ a ∈ e.accesses, ∃ off, off + a.bytes ≤ 16 ∧
      a.address = extractStack s + BitVec.ofNat 64 off) :
    CallAccess (profileExtractScope fast os base s sn mn capacity) (observedAccessEvent e) := by
  have frame a ha (i : Nat) (hi : i < a.bytes) :=
    match data a ha with
    | ⟨off, fits, addr⟩ => (show (extractFrame s).Contains (a.address + BitVec.ofNat 64 i) from by
        rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ frameValid (off + i) (by change off + i < 16; omega))
  refine ⟨?_, ?_, fun _ => id, fun _ => id⟩
  · rintro p (⟨i, hi, rfl⟩ | ⟨a, ha, _, i, hi, rfl⟩)
    · apply Or.inl ∘ Or.inr
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ textValid (site + i) (by
        change site + i < extract.image.size
        omega)
    · exact .inr (.inr (frame a ha i hi))
  · rintro p ⟨a, ha, _, i, hi, rfl⟩
    exact .inr (frame a ha i hi)

private theorem prefix_access {fast os base s sn mn capacity}
    (tv : (extractCodeRegion base).Valid) (fv : (extractFrame s).Valid) :
    ∀ e ∈ extractEntryEvents base s.sp,
      CallAccess (profileExtractScope fast os base s sn mn capacity) (observedAccessEvent e) := by
  intro e h
  simp only [extractEntryEvents, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · apply local_access tv fv _ 0 (by decide) (by simp)
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by change 0 + 8 ≤ 16; decide, by simp [extractStack]⟩
    · exact ⟨8, by change 8 + 8 ≤ 16; decide, rfl⟩
  · exact local_access tv fv _ 4 (by decide) rfl (by simp)
  · exact local_access tv fv _ 8 (by decide) rfl (by simp)

private theorem suffix_access {fast os base s sn mn capacity}
    (tv : (extractCodeRegion base).Valid) (fv : (extractFrame s).Valid) :
    ∀ e ∈ extractReturnEvents (routineAddress base extract + 12#64) (extractStack s) (s.readReg64 .lr),
      CallAccess (profileExtractScope fast os base s sn mn capacity) (observedAccessEvent e) := by
  intro e h
  simp only [extractReturnEvents, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · apply local_access tv fv _ 12 (by decide) rfl
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by change 0 + 8 ≤ 16; decide, by simp⟩
    · exact ⟨8, by change 8 + 8 ≤ 16; decide, rfl⟩
  · exact local_access tv fv _ 16 (by decide) (by rw [BitVec.add_assoc]; rfl) (by simp)

def ProfileExtractScheduled (fast : Bool) (os : System) (base : Addr) (s : Arm64.State)
    (sn mn capacity : Nat) (env : BorrowEnvironment (profileExtractScope fast os base s sn mn capacity)
      (fun _ => True)) (tick : Nat) (inner : List InstructionObservation) (out : Arm64.State) : Prop :=
  ∃ entered middle,
    ScheduledExecution base env tick s (extractEntryEvents base s.sp) entered ∧
    EntryScheduled fast os base env (tick + 3) entered inner middle ∧
    ScheduledExecution base env (tick + 3 + inner.length) middle
      (extractReturnEvents (routineAddress base extract + 12#64) (extractStack s) (s.readReg64 .lr)) out

theorem profile_extract_run {fast : Bool} {os : System} {base : Addr} {s : Crypto.ARM64.CallFrame.State}
    {salt ikm : ByteList} {sn mn capacity : Nat} {authority : Authority}
    (call : ProfileExtractCaller fast os base s.cpu salt ikm sn mn capacity authority)
    (env : BorrowEnvironment (profileExtractScope fast os base s.cpu sn mn capacity) (fun _ => True))
    (tick : Nat) :
    ∃ (out : Arm64.State) (inner : List InstructionObservation) (serial : Crypto.ARM64.CallFrame.State),
      ProfileExtractScheduled fast os base s.cpu sn mn capacity env tick inner out ∧
      ProfileExtractResult fast base s.cpu out salt ikm capacity (profileExtractScope fast os base s.cpu sn mn capacity) ∧
      ProfileEntrySerial fast os base ⟨extractCallee base s.cpu, s.fpcr⟩ salt ikm sn capacity authority
        (profileEntryScope fast os base (extractCallee base s.cpu) sn mn capacity) inner serial ∧ serial.fpcr = s.fpcr ∧
      (∀ e ∈ extractEntryEvents base s.cpu.sp ++ inner ++
        extractReturnEvents (routineAddress base extract + 12#64) (extractStack s.cpu) (s.cpu.readReg64 .lr),
        CallAccess (profileExtractScope fast os base s.cpu sn mn capacity) (observedAccessEvent e)) := by
  let whole := s
  let s := whole.cpu
  let entering := extractCallee base s
  let scope := profileExtractScope fast os base s sn mn capacity
  have available : profileEntryFrameBytes fast + 16 ≤ s.sp.toNat := call.stackAvailable
  have frameAvailable : 16 ≤ s.sp.toNat := by omega
  have frameValid : (extractFrame s).Valid := stackRegion_valid s.sp 16 frameAvailable
  have stackAligned : (extractStack s).toNat % 16 = 0 :=
    Crypto.HMACSHA256.stackRegion_aligned s.sp 16 call.stackAligned (by decide) frameAvailable
  have aligned : s.spAligned = true := by
    rw [Arm64.State.spAligned, stack_mask s.sp call.stackAligned]
    rfl
  have frameMask := stack_mask _ stackAligned
  have prefixRun := extract_prefix_fetched base s call.pc call.running call.code
    aligned frameMask call.writeFirst call.writeSecond
  rw [extract_entry_events base s call.pc aligned frameMask call.writeFirst call.writeSecond] at prefixRun
  have pre := prefix_access (fast := fast) (os := os) (sn := sn) (mn := mn) (capacity := capacity) call.textValid frameValid
  have post := suffix_access (fast := fast) (os := os) (sn := sn) (mn := mn) (capacity := capacity) call.textValid frameValid
  have cover : NestedScope (profileEntryScope fast os base entering sn mn capacity) scope :=
    ⟨fun _ h => h.elim (fun b => .inl (.inl b)) (fun b => .inr (.inl b)), fun _ h => .inl h⟩
  obtain ⟨actualEntering, firstRan, firstCPU, firstCells⟩ :=
    prefixRun.scheduledWithAccess env pre tick s rfl (fun _ _ => rfl)
  obtain ⟨nested, actualMiddle, callEvents, trace, result, fpcr, middleRan, innerOwn, middleCPU, middleCells⟩ :=
    profile_entry_scheduled_in_scope (s := ⟨entering, whole.fpcr⟩) call.callee cover
      env (tick + 3) actualEntering firstCPU firstCells
  let middle := nested.cpu
  have stackAt : middle.sp = extractStack s := result.sp
  have linkAt : middle.pc = routineAddress base extract + 12#64 := result.link
  have nestedAvailable := call.callee.available
  change profileEntryFrameBytes fast ≤ (extractStack s).toNat at nestedAvailable
  have frameOverWorkspace : (extractFrame s).Disjoint (profileEntryFrame fast entering) := by
    have spEnd := frame_base_end (extractStack s) (profileEntryFrameBytes fast) nestedAvailable
    intro p both
    obtain ⟨wrapper, inner⟩ := both
    change (extractStack s).toNat ≤ p.toNat ∧ p.toNat < (extractStack s).toNat + 16 at wrapper
    change ((extractStack s) - BitVec.ofNat 64 (profileEntryFrameBytes fast)).toNat ≤ p.toNat ∧
      p.toNat < ((extractStack s) - BitVec.ofNat 64 (profileEntryFrameBytes fast)).toNat +
        profileEntryFrameBytes fast at inner
    omega
  have still (p : Addr) (outside : ¬ (profileEntryScope fast os base entering sn mn capacity).exclusive p) :
      middle.mem.cells p = (extractSaved s).cells p := by
    have noFrame : ¬ (profileEntryFrame fast entering).Contains p := fun h => outside (.inl h)
    by_cases enough : hmacScratchRequired ikm ≤ capacity
    · apply result.frame p noFrame
      · intro written
        exact outside (.inr (.inl (regionSlice_inside (entryScratch entering capacity) 8 (88 + ikm.bytes.size)
          call.callee.scratchValid (by change 8 + (88 + ikm.bytes.size) ≤ capacity; unfold hmacScratchRequired at enough; omega) p written)))
      · exact fun written => outside (.inr (.inr written))
    · apply result.smallFrame (Nat.lt_of_not_ge enough) p
      rw [profile_entry_spill fast entering]
      intro hit
      exact noFrame (regionSlice_inside _ _ _ (stackRegion_valid _ _ call.callee.available)
        (by change profileEntryFrameBytes fast - 160 + 96 ≤ profileEntryFrameBytes fast
            have := profile_entry_frame_min fast; omega) p hit)
  have savedUntouched (p : Addr) (present : (extractFrame s).Contains p) :
      middle.mem.cells p = (extractSaved s).cells p := by
    apply still
    rintro (frame | scratch | output)
    · exact frameOverWorkspace p ⟨present, frame⟩
    · exact call.scratchAway p ⟨present, scratch⟩
    · exact call.outputAway p ⟨present, output⟩
  have savedByte (off : Nat) (fits : off + 8 ≤ 16) (i : Nat) (hi : i < 8) :
      middle.mem.cells (extractStack s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
        (extractSaved s).cells (extractStack s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact savedUntouched _ (caller_region_contains_offset _ frameValid (off + i) (by
      change off + i < 16; omega))
  have read (off : Nat) (fits : off + 8 ≤ 16)
      (old : s.mem.canRead (extractStack s + BitVec.ofNat 64 off) 8 = true) :
      middle.mem.canRead (middle.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [stackAt, canRead_cells_eq _ _ _ _ (savedByte off fits)]
    exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ old)
  have firstRead : middle.mem.canRead middle.sp 8 = true := by simpa using read 0 (by decide) (by simpa using call.readFirst)
  have secondRead := read 8 (by decide) call.readSecond
  have loaded : (extractProgram base).CodeLoaded entering.mem := by
    apply codeLoaded_writeSized (codeLoaded_writeSized call.code .X64 _ _ call.writeFirst) .X64
    rw [canWrite_writeSized]
    exact call.writeSecond
  have codeAfter : (extractProgram base).CodeLoaded middle.mem := by
    apply codeLoaded_of_cells loaded
    intro i hi
    apply still
    exact call.nestedText _ (caller_region_contains_offset (extractCodeRegion base) call.textValid i
      (by simpa [extractProgram, programAt] using hi))
  have middleAligned : middle.spAligned = true := by
    rw [Arm64.State.spAligned, stackAt, stack_mask _ stackAligned]
    rfl
  have suffixRun := extract_suffix_fetched base middle linkAt result.live codeAfter middleAligned firstRead secondRead
  have word (off : Nat) (fits : off + 8 ≤ 16) :
      middle.mem.read64 (extractStack s + BitVec.ofNat 64 off) =
      (extractSaved s).read64 (extractStack s + BitVec.ofNat 64 off) :=
    read64_eq_of_cells _ (fun i => savedByte off fits i.val i.isLt)
  have firstWord : middle.mem.read64 (extractStack s) = (extractSaved s).read64 (extractStack s) := by
    simpa using word 0 (by decide)
  have savedFP := firstWord.trans (saved_words s).1
  have savedLR := (word 8 (by decide)).trans (saved_words s).2
  have returnAddress : middle.mem.read64 (middle.sp + 8#64) = s.readReg64 .lr := by rw [stackAt, savedLR]
  rw [extract_return_events middle middleAligned firstRead secondRead, returnAddress, stackAt, linkAt] at suffixRun
  obtain ⟨out, lastRan, lastCPU, lastCells⟩ :=
    suffixRun.scheduledWithAccess env post (tick + 3 + callEvents.length) actualMiddle middleCPU middleCells
  have reg (r : Arm64.Reg) : out.readReg64 r = (extractReturn middle).readReg64 r :=
    (congrArg (fun t : Arm64.State => t.readReg64 r) lastCPU).symm
  refine ⟨out, callEvents, nested, ⟨actualEntering, actualMiddle, firstRan, middleRan, lastRan⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trace, fpcr, ?_⟩
  · exact (reg _).trans ((extractReturn_reg middle 0 (by decide) (by decide)).trans result.status)
  · apply (congrArg Arm64.State.sp lastCPU).symm.trans
    change middle.sp + 16#64 = s.sp
    rw [stackAt]
    exact BitVec.sub_add_cancel s.sp 16#64
  · exact (congrArg Arm64.State.pc lastCPU).symm.trans returnAddress
  · exact (congrArg Arm64.State.status lastCPU).symm.trans result.live
  · intro i
    rw [reg]
    by_cases fp : i.val = 0
    · simp only [savedRegister, fp, if_true]
      change middle.mem.read64 middle.sp = _
      rw [result.sp]
      exact savedFP
    by_cases lr : i.val = 1
    · simp only [savedRegister, fp, lr, if_false, if_true]
      change middle.mem.read64 (middle.sp + 8#64) = _
      rw [result.sp]
      exact savedLR
    let r := BitVec.ofNat 5 (17 + i.val)
    have idx : r.toNat = 17 + i.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    have notFP : r ≠ 29#5 := by
      intro h
      rw [h] at idx
      change 29 = _ at idx
      have := i.isLt
      omega
    have notLR : r ≠ 30#5 := by
      intro h
      rw [h] at idx
      change 30 = _ at idx
      have := i.isLt
      omega
    have register : savedRegister i.val = .gpr r := by simp only [savedRegister, fp, lr, if_false, r]
    have carried := result.saved i
    rw [register] at carried ⊢
    exact (extractReturn_reg middle r notFP notLR).trans
      (carried.trans (extractCallee_reg base s r notFP notLR))
  · have into : FinishPlatform s entering :=
      ⟨extractCallee_reg base s 18 (by decide) (by decide), fun _ _ _ => rfl, rfl, rfl⟩
    have leave : FinishPlatform middle (extractReturn middle) :=
      ⟨extractReturn_reg middle 18 (by decide) (by decide), fun _ _ _ => rfl, rfl, rfl⟩
    have final : FinishPlatform (extractReturn middle) out :=
      ⟨reg _, fun r _ _ => (congrArg (fun t : Arm64.State => t.readVReg128 r) lastCPU).symm,
        (congrArg Arm64.State.fpsr lastCPU).symm, (congrArg Arm64.State.tpidrEl0 lastCPU).symm⟩
    exact final.trans (leave.trans (result.platform.trans into))
  · intro small p held noFrame noSpill
    exact (lastCells p held).symm.trans ((result.smallFrame small p noSpill).trans (extractSaved_frame frameValid noFrame))
  · intro enough
    have ptr : entering.readReg64 .x3 = whole.cpu.readReg64 .x3 :=
      extractCallee_reg base s 3 (by decide) (by decide)
    rw [← ptr, ← result.mac enough]
    apply Vector.ext
    intro i hi
    simp only [memoryBytes32, Vector.getElem_ofFn, Arm64.Memory.read8]
    have hit : (entryMac entering).Contains (entering.readReg64 .x3 + BitVec.ofNat 64 i) :=
      caller_region_contains_offset (entryMac entering) call.callee.macValid i hi
    rw [← lastCells _ (.inr (.inl (.inr (.inr hit))))]
    rfl
  · intro enough
    have ptr : entering.readReg64 .x2 = whole.cpu.readReg64 .x2 :=
      extractCallee_reg base s 2 (by decide) (by decide)
    rw [← ptr]
    have fits : 8 + (capacity - 8) ≤ capacity := by have := call.callee.capacityMin; omega
    apply (result.scratch enough).preserved (hmacInner_layout _ _ _ enough) (extent := capacity - 8)
      (by rfl) (regionSlice_valid _ _ _ call.callee.scratchValid fits)
    intro p hit
    exact (lastCells _ (.inr (.inl (.inr (.inl
      (regionSlice_inside (entryScratch entering capacity) 8 (capacity - 8) call.callee.scratchValid fits p hit)))))).symm
  · intro p held noFrame noStack noScratch noMac
    have keep := result.frame p noStack (by
      simpa only [extractCallee_reg base s 2 (by decide) (by decide)] using noScratch) (by
      simpa only [entryMac, extractCallee_reg base s 3 (by decide) (by decide)] using noMac)
    exact (lastCells p held).symm.trans (keep.trans (extractSaved_frame frameValid noFrame))
  · intro e h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact pre e h
    · exact innerOwn e h
    · exact post e h

end Crypto.HKDFSHA256.ARM64
