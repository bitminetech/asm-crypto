import Proofs.HMACSHA256.X86FinishProfileBody

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference FinishProfile
open KeyProfile (System)
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset memoryBytes32)

set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

def finishSHAFrameSpan (fast : Bool) : Nat := if fast then 136 else 512

def profileFinishWorkspace (fast : Bool) (s : Cpu) : Region :=
  stackRegion (s.regs.get .rsp) (finishSHAFrameBytes fast + 192)

def profileFinishText (fast : Bool) (os : System) (base : Val) : Region := ⟨base, (x86Finish os fast).image.size⟩

private theorem finish_sha_loaded_cells {fast : Bool} {base : Val} {s t : Cpu}
    (loaded : finishSHALoaded fast base s)
    (same : ∀ i < (finishSHAImage fast base).bytes,
      t.mem.read (base + BitVec.ofNat 64 i) = s.mem.read (base + BitVec.ofNat 64 i)) :
    finishSHALoaded fast base t := by
  cases fast
  · intro i hi
    exact (same i hi).trans (loaded i hi)
  · intro i hi
    exact (same i hi).trans (loaded i hi)

structure ProfileFinishCaller (fast : Bool) (os : System) (base : Val) (s : Cpu) (inner : ByteList) (k0 : HmacKeyBlock) (extent : Nat) (authority : Authority) : Prop where
  layout : inner.WellFormed
  accessible : inner.size ≤ extent
  sizeBound : inner.size < 2^64
  lengthBound : inner.bytes.size < 2^61
  typed : EncodedByteList (byteView s.mem) (s.regs.get .rdi) inner
  keyAt : ∀ i : Fin 64, s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = k0[i.val].toBitVec
  pc : s.rip = base
  live : s.ms = none
  direction : s.flags.df = false
  helperLoaded : (x86Finish os fast).Loaded base s.mem.read
  shaLoaded : finishSHALoaded fast (x86SHATarget os fast base) s
  shaAligned : (x86SHATarget os fast base).toNat % 16 = 0
  shaCanonical : canonical (x86SHATarget os fast base) = true
  helperValid : (profileFinishText fast os base).Valid
  helperExecutable : ∀ p, (profileFinishText fast os base).Contains p → authority.executable p ∧ canonical p = true
  returnRead : ∀ p, (finishReturn s).Contains p → authority.readable p ∧ canonical p = true
  stackHelper : (profileFinishWorkspace fast s).Disjoint (profileFinishText fast os base)
  macHelper : (finishMac s).Disjoint (profileFinishText fast os base)
  keyAligned : (s.regs.get .rsi).toNat % 8 = 0
  macAligned : (s.regs.get .rdx).toNat % 8 = 0
  available : finishSHAFrameBytes fast + 192 ≤ (s.regs.get .rsp).toNat
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  inputAligned : (s.regs.get .rdi).toNat % 8 = 0
  inputValid : (finishInput s extent).Valid
  keyValid : (finishKey s).Valid
  macValid : (finishMac s).Valid
  imageValid : (finishSHAImage fast (x86SHATarget os fast base)).Valid
  returnValid : (finishReturn s).Valid
  stackInput : (profileFinishWorkspace fast s).Disjoint (finishInput s extent)
  stackKey : (profileFinishWorkspace fast s).Disjoint (finishKey s)
  stackMac : (profileFinishWorkspace fast s).Disjoint (finishMac s)
  stackImage : (profileFinishWorkspace fast s).Disjoint (finishSHAImage fast (x86SHATarget os fast base))
  returnMac : (finishReturn s).Disjoint (finishMac s)
  macInput : (finishMac s).Disjoint (finishInput s extent)
  macKey : (finishMac s).Disjoint (finishKey s)
  macImage : (finishMac s).Disjoint (finishSHAImage fast (x86SHATarget os fast base))
  inputCanonical : ∀ p, (finishInput s extent).Contains p → canonical p = true
  keyCanonical : ∀ p, (finishKey s).Contains p → canonical p = true
  macCanonical : ∀ p, (finishMac s).Contains p → canonical p = true
  stackCanonical : ∀ p, (profileFinishWorkspace fast s).Contains p → canonical p = true
  codeCanonical : ∀ p, (finishSHAImage fast (x86SHATarget os fast base)).Contains p → canonical p = true
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  innerLinkCanonical : canonical (base + 0x21#64) = true
  outerLinkCanonical : canonical (base + 0xaf#64) = true
  inputRead : ∀ p, (finishInput s extent).Contains p → authority.readable p
  keyRead : ∀ p, (finishKey s).Contains p → authority.readable p
  macWrite : ∀ p, (finishMac s).Contains p → authority.writable p
  stackRead : ∀ p, (profileFinishWorkspace fast s).Contains p → authority.readable p
  stackWrite : ∀ p, (profileFinishWorkspace fast s).Contains p → authority.writable p
  imageRead : ∀ p, (finishSHAImage fast (x86SHATarget os fast base)).Contains p → authority.readable p
  shaExecutable : ∀ i < finishSHACodeBytes fast, authority.executable (x86SHATarget os fast base + BitVec.ofNat 64 i)

theorem profile_finish_ready (fast : Bool) (os : System) (base : Val) (s : Cpu)
    (inner : ByteList) (k0 : HmacKeyBlock) (extent : Nat) (authority : Authority)
    (g : ProfileFinishCaller fast os base s inner k0 extent authority) :
    ∃ after, ∃ body : ProfileFinishBody fast os base (enteredFrame .finish s) after inner k0 extent authority,
      (x86Finish os fast).Loaded base body.afterInner.mem.read ∧
      (x86Finish os fast).Loaded base after.mem.read ∧
      (∀ p, ¬ (profileFinishWorkspace fast s).Contains p → ¬ (finishMac s).Contains p →
        after.mem.read p = s.mem.read p) ∧
      after.mem.readSize .q (after.regs.get .rsp + 184#64) = s.mem.readSize .q (s.regs.get .rsp) ∧
      (∀ i : Fin 6,
        after.mem.readSize .q (after.regs.get .rsp + 136#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
          s.regs.get (savedReg i)) := by
  have layout := g.layout
  have accessible := g.accessible
  have sizeBound := g.sizeBound
  have lengthBound := g.lengthBound
  have typed := g.typed
  have keyAt := g.keyAt
  have pc := g.pc
  have live := g.live
  have shaLoaded := g.shaLoaded
  have shaCanon := g.shaCanonical
  let lower := finishSHAFrameBytes fast
  let sp := s.regs.get .rsp
  let whole := profileFinishWorkspace fast s
  let start := enteredFrame .finish s
  let saves := regionSlice whole (lower + 144) 48
  let nested := regionSlice whole 0 (finishSHAFrameSpan fast)
  let push := regionSlice whole lower 8
  let outer := regionSlice whole (lower + 8) 120
  let localPrefix := regionSlice whole (lower + 8) 88
  let innerOut := regionSlice whole (lower + 96) 32
  let first := profileInnerCall os fast base start
  have nestedBelow : finishSHAFrameSpan fast ≤ lower + 8 := by cases fast <;> decide
  have nestedFits : 0 + finishSHAFrameSpan fast ≤ lower + 192 := by omega
  have available : lower + 192 ≤ sp.toNat := g.available
  have valid : whole.Valid := stackRegion_valid sp (lower + 192) g.available
  have fits (off n : Nat) (ok : off + n ≤ (lower + 192)) : off + n ≤ whole.bytes := ok
  have regionValid (off n : Nat) (ok : off + n ≤ (lower + 192)) : (regionSlice whole off n).Valid :=
    regionSlice_valid _ _ _ valid (fits _ _ ok)
  have inside (off n : Nat) (ok : off + n ≤ (lower + 192)) (p : Val) (h : (regionSlice whole off n).Contains p) :
      whole.Contains p := regionSlice_inside _ _ _ valid (fits _ _ ok) p h
  have delta (off n : Nat) (ok : off + n ≤ (lower + 192)) (p : Val) (h : ¬ (regionSlice whole off n).Contains p) :
      n ≤ (p - (regionSlice whole off n).base).toNat :=
    caller_outside_delta _ (regionValid off n ok) p h
  have area (off n : Nat) (ok : off ≤ (lower + 192)) :
      regionSlice whole off n = ⟨sp - BitVec.ofNat 64 ((lower + 192) - off), n⟩ :=
    stackRegion_slice sp (lower + 192) off n ok
  have savedBaseAt : saves.base = savedBase s := by
    change (regionSlice whole (lower + 144) 48).base = _
    rw [area _ _ (by omega)]
    change sp - BitVec.ofNat 64 (lower + 192 - (lower + 144)) = sp - 48#64
    congr 2
    omega
  have innerOutAt : innerOut = ⟨sp - 96#64, 32⟩ := by
    change regionSlice whole (lower + 96) 32 = _
    rw [area _ _ (by omega)]
    rw [show lower + 192 - (lower + 96) = 96 by omega]
  have pushAt : push = ⟨sp - 192#64, 8⟩ := by
    change regionSlice whole lower 8 = _
    rw [area _ _ (by omega)]
    rw [show lower + 192 - lower = 192 by omega]
  have prefixAt : localPrefix = ⟨sp - 184#64, 88⟩ := by
    change regionSlice whole (lower + 8) 88 = _
    rw [area _ _ (by omega)]
    rw [show lower + 192 - (lower + 8) = 184 by omega]
  have startSP : start.regs.get .rsp = sp - 184#64 := by
    rw [entered_frame_stack, HmacRoutine.locals, BitVec.sub_sub]
    rfl
  have startPC : start.rip = base + 0x11#64 := by rw [entered_frame_pc, pc]; rfl
  have startLive := (entered_frame_live .finish s).trans live
  have startIn := entered_frame_register .finish s .rdi (by decide)
  have startKey := entered_frame_register .finish s .rsi (by decide)
  have startDest : start.regs.get .rdx = s.regs.get .rdx := entered_frame_register .finish s .rdx (by decide)
  obtain ⟨firstIn, firstOut, _, _, firstSP, firstMem⟩ := inner_call_registers start
  change first.regs.get .rsp = _ at firstSP
  change first.regs.get .rsi = _ at firstOut
  change first.mem = _ at firstMem
  have firstArg : first.regs.get .rdi = s.regs.get .rdi := firstIn.trans startIn
  have firstDest : outputRegion first = innerOut := by
    change (⟨first.regs.get .rsi, 32⟩ : Region) = _
    rw [firstOut, startSP, innerOutAt]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have firstSrc : inputRegion first extent = finishInput s extent := by simp [inputRegion, finishInput, firstArg]
  have firstStack : finishSHAFrame fast first = nested := by
    have root : first.regs.get .rsp = sp - 192#64 := by
      rw [firstSP, startSP, BitVec.sub_sub]
      rfl
    change _ = regionSlice whole 0 (finishSHAFrameSpan fast)
    rw [area 0 _ (by omega)]
    cases fast <;> simp only [finishSHAFrame, finishSHAFrameSpan, Bool.false_eq_true, if_false, if_true,
      Crypto.X86_64.stackRegion, Crypto.X86_64.SHA.stackBuffer, frameBase, root, BitVec.sub_sub,
      Nat.sub_zero, lower, finishSHAFrameBytes] <;> rfl
  have slot : first.regs.get .rsp = push.base := by
    rw [firstSP, startSP, BitVec.sub_sub, pushAt]
    rfl
  have selection (current : Cpu) (same : current.regs.get .rsp = start.regs.get .rsp) :
      current.regs.get .rsp - 8#64 = push.base := by rw [same, ← firstSP, slot]
  have callStackAlignment : (push.base).toNat % 16 = 8 := by
    rw [pushAt]
    change (sp - BitVec.ofNat 64 192).toNat % 16 = 8
    have bound := frame_base_end sp 192 (by omega)
    have align := g.aligned
    change sp.toNat % 16 = 8 at align
    omega
  have prefixBase : localPrefix.base = start.regs.get .rsp := by
    rw [prefixAt, startSP]
  have atSaves (p : Val) (noSaves : ¬ saves.Contains p) : start.mem.read p = s.mem.read p := by
    have d := delta (lower + 144) 48 (by omega) p noSaves
    change 48 ≤ (p - saves.base).toNat at d
    rw [savedBaseAt] at d
    exact frame_saved_outside .finish s p d
  have atPush (p : Val) (noPush : ¬ push.Contains p) : first.mem.read p = start.mem.read p := by
    rw [firstMem, selection start rfl]
    exact store64_outside _ _ _ _ (delta lower 8 (by omega) p noPush)
  have imageByte (i : Nat) (hi : i < (finishSHAImage fast (x86SHATarget os fast base)).bytes) :
      (finishSHAImage fast (x86SHATarget os fast base)).Contains (x86SHATarget os fast base + BitVec.ofNat 64 i) := by
    have geometry (a : Val) : (finishSHAImage fast a).base = a := by cases fast <;> rfl
    have one := caller_region_contains_offset _ g.imageValid i hi
    rw [geometry] at one
    exact one
  have imageElsewhere (p : Val) (image : (finishSHAImage fast (x86SHATarget os fast base)).Contains p) :
      ¬ whole.Contains p := fun h => g.stackImage p ⟨h, image⟩
  have firstLoaded : finishSHALoaded fast (x86SHATarget os fast base) first := by
    apply finish_sha_loaded_cells g.shaLoaded
    intro i hi
    let p := x86SHATarget os fast base + BitVec.ofNat 64 i
    have off : ¬ whole.Contains p := imageElsewhere p (imageByte i hi)
    exact (atPush p (fun h => off (inside lower 8 (by omega) p h))).trans
      (atSaves p (fun h => off (inside (lower + 144) 48 (by omega) p h)))
  have firstEncoding : EncodedByteList (byteView first.mem) (first.regs.get .rdi) inner := by
    rw [firstArg]
    apply typed.preserved layout accessible g.inputValid
    intro p h
    have off : ¬ whole.Contains p := fun q => g.stackInput p ⟨q,h⟩
    have same := (atPush p (fun q => off (inside lower 8 (by omega) p q))).trans
      (atSaves p (fun q => off (inside (lower + 144) 48 (by omega) p q)))
    exact congrArg (fun byte => some (none, byte)) same
  have entryForFirst : FinishSHAResources fast (x86SHATarget os fast base) first extent authority := by
    have src : (first.regs.get .rdi).toNat % 8 = 0 := firstArg.symm ▸ g.inputAligned
    have dst : (first.regs.get .rsi).toNat % 8 = 0 := by
      rw [firstOut, startSP, BitVec.toNat_add]
      have saved := frame_base_end sp 184 (by omega)
      have align := g.aligned
      change sp.toNat % 16 = 8 at align
      change (((sp - BitVec.ofNat 64 184).toNat + 88) % 2^64) % 8 = 0
      omega
    have space : lower ≤ (first.regs.get .rsp).toNat := by
      rw [firstSP, startSP, BitVec.sub_sub]
      have endAt := frame_base_end sp 192 (by omega)
      change lower ≤ (sp - BitVec.ofNat 64 192).toNat
      omega
    have returnSlot : Crypto.X86_64.SHA.returnSlot first = push := by
      change (⟨first.regs.get .rsp, 8⟩ : Region) = _
      rw [slot]
      rfl
    refine ⟨firstLoaded, g.shaAligned, slot.symm ▸ callStackAlignment, space, returnSlot.symm ▸ regionValid lower 8 (by omega),
      ?_, ?_, src, dst, firstSrc.symm ▸ g.inputValid, firstDest.symm ▸ regionValid (lower + 96) 32 (by omega),
      firstStack.symm ▸ regionValid 0 _ nestedFits, g.imageValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g.codeCanonical, ?_,
      ?_, ?_, g.imageRead, ?_, ?_, g.shaExecutable⟩
    · rw [returnSlot, firstDest]
      exact regionSlices_disjoint whole lower 8 (lower + 96) 32 valid (by omega) (fits _ _ (by omega))
    · rw [returnSlot]
      exact fun p h => ⟨g.stackRead p (inside lower 8 (by omega) p h),
        g.stackCanonical p (inside lower 8 (by omega) p h)⟩
    · rw [firstSrc, firstStack]; exact fun p h => g.stackInput p ⟨inside 0 _ nestedFits p h.2, h.1⟩
    · rw [firstStack]; exact fun p h => imageElsewhere p h.1 (inside 0 _ nestedFits p h.2)
    · rw [firstStack, firstDest]; exact regionSlices_disjoint whole 0 _ (lower + 96) 32 valid
        (by have := nestedBelow; omega) (fits _ _ (by omega))
    · rw [firstDest]; exact fun p h => imageElsewhere p h.1 (inside (lower + 96) 32 (by omega) p h.2)
    · rw [firstSrc, firstDest]; exact fun p h => g.stackInput p ⟨inside (lower + 96) 32 (by omega) p h.2, h.1⟩
    · rw [firstSrc]; exact g.inputCanonical
    · rw [firstStack]; exact fun p h => g.stackCanonical p (inside 0 _ nestedFits p h)
    · rw [firstDest]; exact fun p h => g.stackCanonical p (inside (lower + 96) 32 (by omega) p h)
    · rw [firstSrc]; exact g.inputRead
    · rw [firstStack]; exact fun p h => g.stackRead p (inside 0 _ nestedFits p h)
    · rw [firstStack]; exact fun p h => g.stackWrite p (inside 0 _ nestedFits p h)
    · rw [firstDest]; exact fun p h => g.stackWrite p (inside (lower + 96) 32 (by omega) p h)
  let origin := base - BitVec.ofInt 64 finish.offset
  have originAt : routineAddress origin finish = base := BitVec.sub_add_cancel _ _
  have innerLink : first.mem.readSize .q (first.regs.get .rsp) = base + 0x21#64 :=
    (inner_link origin start (by rw [originAt]; exact startPC)).trans (congrArg (· + 0x21#64) originAt)
  have readyFirst := finish_sha_entry entryForFirst layout accessible sizeBound lengthBound firstEncoding
    (show first.rip = _ from rfl) startLive (by rw [innerLink]; exact g.innerLinkCanonical)
  have keyOutside (i : Fin 64) : ¬ whole.Contains (start.regs.get .rsi + BitVec.ofNat 64 i.val) := by
    rw [startKey]
    exact fun h => g.stackKey _ ⟨h, caller_region_contains_offset _ g.keyValid i.val i.isLt⟩
  have padBase : (regionSlice whole (lower + 32) 64).base = start.regs.get .rsp + 24#64 := by
    rw [area (lower + 32) 64 (by omega), startSP]
    change sp - BitVec.ofNat 64 (lower + 192 - (lower + 32)) = _
    rw [show lower + 192 - (lower + 32) = 160 from by omega, BitVec.sub_eq_add_neg,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  obtain ⟨after, ⟨body⟩⟩ := profile_finish_body fast os base start inner k0 extent authority startLive startPC shaCanon
    g.outerLinkCanonical lengthBound readyFirst
    (by intro i; rw [atPush _ (fun h => keyOutside i (inside lower 8 (by omega) _ h)),
      atSaves _ (fun h => keyOutside i (inside (lower + 144) 48 (by omega) _ h)), startKey]; exact keyAt i)
    (by rw [firstStack]; exact fun i h => keyOutside i (inside 0 _ nestedFits _ h))
    (by rw [firstDest]; exact fun i h => keyOutside i (inside (lower + 96) 32 (by omega) _ h))
    (by
      intro i
      have h := delta (lower + 8) 24 (by omega) _ (fun hit => keyOutside i (inside (lower + 8) 24 (by omega) _ hit))
      have addr : (regionSlice whole (lower + 8) 24).base = start.regs.get .rsp := prefixBase
      rwa [addr] at h)
    (by
      intro i
      have h := delta (lower + 32) 64 (by omega) _ (fun hit => keyOutside i (inside (lower + 32) 64 (by omega) _ hit))
      rwa [padBase] at h)
    (by
      intro mid events header mask outerList serial result headerRun maskRun padRun listSP listMac listFrame
      let last := profileOuterCall os fast base outerList
      obtain ⟨arg, out, stk, callMemory⟩ := outer_call_registers outerList
      change last.regs.get .rdi = _ at arg
      change last.regs.get .rsi = _ at out
      change last.regs.get .rsp = _ at stk
      change last.mem = _ at callMemory
      have main : inputRegion last 120 = outer := by
        change (⟨(profileOuterCall os fast base outerList).regs.get .rdi, 120⟩ : Region) = ⟨outer.base, 120⟩
        rw [arg, listSP, show outer.base = start.regs.get .rsp from prefixBase]
      have target : outputRegion last = finishMac s := by
        change (⟨(profileOuterCall os fast base outerList).regs.get .rsi, 32⟩ : Region) = ⟨s.regs.get .rdx, 32⟩
        rw [out, listMac, startDest]
      have stack : finishSHAFrame fast last = nested := by
        have same : last.regs.get .rsp = first.regs.get .rsp := stk.trans ((selection outerList listSP).trans slot.symm)
        unfold finishSHAFrame
        cases fast <;> simp only [if_false, if_true, Bool.false_eq_true, Crypto.X86_64.stackRegion,
          Crypto.X86_64.SHA.stackBuffer, frameBase, same] <;> exact firstStack
      have lastSlot : last.regs.get .rsp = push.base := stk.trans (selection outerList listSP)
      have code : finishSHALoaded fast (x86SHATarget os fast base) last := by
        apply finish_sha_loaded_cells firstLoaded
        intro i hi
        let p := x86SHATarget os fast base + BitVec.ofNat 64 i
        have off := imageElsewhere p (imageByte i hi)
        rw [callMemory, selection outerList listSP,
          store64_outside _ _ _ _ (delta lower 8 (by omega) p (fun h => off (inside lower 8 (by omega) p h))),
          listFrame p (by rw [← prefixBase]; exact delta (lower + 8) 88 (by omega) p (fun h => off (inside (lower + 8) 88 (by omega) p h))),
          result.frame p (by rw [firstDest]; exact fun h => off (inside (lower + 96) 32 (by omega) p h))
            (by rw [firstStack]; exact fun h => off (inside 0 _ nestedFits p h))]

      have retRegion : Crypto.X86_64.SHA.returnSlot last = push := by
        change (⟨last.regs.get .rsp, 8⟩ : Region) = _
        rw [lastSlot]
        rfl
      have space : lower ≤ (last.regs.get .rsp).toNat := by rw [lastSlot, ← slot]; exact entryForFirst.stackAvailable
      have align : (last.regs.get .rdi).toNat % 8 = 0 := by
        rw [arg, listSP, startSP]
        have known := frame_base_end sp 184 (by omega)
        have aligned := g.aligned
        change sp.toNat % 16 = 8 at aligned
        change (sp - BitVec.ofNat 64 184).toNat % 8 = 0
        omega
      refine ⟨code, g.shaAligned, lastSlot.symm ▸ callStackAlignment, space,
        retRegion.symm ▸ regionValid lower 8 (by omega), ?_, ?_, align, ?_,
        main.symm ▸ regionValid (lower + 8) 120 (by omega), target.symm ▸ g.macValid,
        stack.symm ▸ regionValid 0 _ nestedFits, g.imageValid, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, g.codeCanonical, ?_, ?_, ?_, g.imageRead, ?_, ?_, g.shaExecutable⟩
      · rw [retRegion, target]; exact fun p h => g.stackMac p ⟨inside lower 8 (by omega) p h.1, h.2⟩
      · rw [retRegion]; exact fun p h => ⟨g.stackRead p (inside lower 8 (by omega) p h),
          g.stackCanonical p (inside lower 8 (by omega) p h)⟩
      · rw [out, listMac, startDest]; exact g.macAligned
      · rw [main, stack]; exact fun p h =>
          regionSlices_disjoint whole 0 _ (lower + 8) 120 valid (by simpa only [Nat.zero_add] using nestedBelow) (fits _ _ (by omega)) p ⟨h.2, h.1⟩
      · rw [stack]; exact fun p h => imageElsewhere p h.1 (inside 0 _ nestedFits p h.2)
      · rw [stack, target]; exact fun p h => g.stackMac p ⟨inside 0 _ nestedFits p h.1, h.2⟩
      · rw [target]; exact fun p h => g.macImage p ⟨h.2, h.1⟩
      · rw [main, target]; exact fun p h => g.stackMac p ⟨inside (lower + 8) 120 (by omega) p h.1, h.2⟩
      · rw [main]; exact fun p h => g.stackCanonical p (inside (lower + 8) 120 (by omega) p h)
      · rw [stack]; exact fun p h => g.stackCanonical p (inside 0 _ nestedFits p h)
      · rw [target]; exact g.macCanonical
      · rw [main]; exact fun p h => g.stackRead p (inside (lower + 8) 120 (by omega) p h)
      · rw [stack]; exact fun p h => g.stackRead p (inside 0 _ nestedFits p h)
      · rw [stack]; exact fun p h => g.stackWrite p (inside 0 _ nestedFits p h)
      · rw [target]; exact g.macWrite)
  have writesPreserved (p : Val) (offNested : ¬ nested.Contains p) (offDigest : ¬ innerOut.Contains p)
      (offPrefix : ¬ localPrefix.Contains p) (offPushOuter : ¬ push.Contains p) (offMac : ¬ (finishMac s).Contains p) :
      after.mem.read p = start.mem.read p := by
    obtain ⟨_, output, stack, memory⟩ := outer_call_registers body.outerList
    change (profileOuterCall os fast base body.outerList).regs.get .rsi = _ at output
    change (profileOuterCall os fast base body.outerList).regs.get .rsp = _ at stack
    change (profileOuterCall os fast base body.outerList).mem = _ at memory
    have outputReg : outputRegion (profileOuterCall os fast base body.outerList) = finishMac s := by
      change (⟨(profileOuterCall os fast base body.outerList).regs.get .rsi, 32⟩ : Region) = ⟨s.regs.get .rdx, 32⟩
      rw [output, body.outerListMac, startDest]
    have stackReg : finishSHAFrame fast (profileOuterCall os fast base body.outerList) = nested := by
      have same : (profileOuterCall os fast base body.outerList).regs.get .rsp = first.regs.get .rsp :=
        stack.trans ((selection body.outerList body.outerListSP).trans slot.symm)
      unfold finishSHAFrame
      cases fast <;> simp only [if_false, if_true, Bool.false_eq_true, Crypto.X86_64.stackRegion,
        Crypto.X86_64.SHA.stackBuffer, frameBase, same] <;> exact firstStack
    have offPush : ¬ push.Contains p := fun hit => offPushOuter hit
    rw [body.outerResult.frame p (by rwa [outputReg]) (by rwa [stackReg]), memory,
      selection body.outerList body.outerListSP, store64_outside _ _ _ _ (delta lower 8 (by omega) p offPush),
      body.outerListFrame p (by rw [body.afterInnerSP, ← prefixBase]; exact delta (lower + 8) 88 (by omega) p offPrefix),
      body.innerResult.frame p (by rwa [firstDest]) (by rwa [firstStack])]
    exact atPush p offPush
  have preserveOutside (p : Val) (offStack : ¬ whole.Contains p) (offMac : ¬ (finishMac s).Contains p) :
      after.mem.read p = s.mem.read p :=
    (writesPreserved p (fun h => offStack (inside 0 _ nestedFits p h))
       (fun h => offStack (inside (lower + 96) 32 (by omega) p h))
       (fun h => offStack (inside (lower + 8) 88 (by omega) p h))
       (fun h => offStack (inside lower 8 (by omega) p h)) offMac).trans
       (atSaves p (fun h => offStack (inside (lower + 144) 48 (by omega) p h)))
  have returnAt : after.regs.get .rsp + 184#64 = sp := by rw [body.sp, startSP, BitVec.sub_add_cancel]
  have returnValue : after.mem.readSize .q (after.regs.get .rsp + 184#64) = s.mem.readSize .q sp := by
    rw [returnAt]
    apply Mem.readN_congr
    intro i hi
    let p := sp + BitVec.ofNat 64 i
    have h := caller_region_contains_offset (finishReturn s) g.returnValid i hi
    have off : ¬ whole.Contains p := by
      have endAt := frame_base_end sp (lower + 192) available
      intro held
      change (sp - BitVec.ofNat 64 (lower + 192)).toNat ≤ p.toNat ∧ p.toNat < (sp - BitVec.ofNat 64 (lower + 192)).toNat + (lower + 192) at held
      change sp.toNat ≤ p.toNat ∧ p.toNat < sp.toNat + 8 at h
      omega
    exact preserveOutside p off (fun mac => g.returnMac p ⟨h, mac⟩)
  have saveAt : after.regs.get .rsp + 136#64 = savedBase s := by
    rw [body.sp, entered_frame_stack, HmacRoutine.locals, BitVec.sub_add_cancel]
    rfl
  have saveValues (i : Fin 6) :
      after.mem.readSize .q (after.regs.get .rsp + 136#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
        s.regs.get (savedReg i) := by
    rw [saveAt]
    refine (Mem.readN_congr _ _ _ 8 ?_).trans (frame_saved_word .finish s i)
    intro j hj
    let p := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j
    have inSaves : saves.Contains p := by
      change saves.Contains (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← savedBaseAt]
      exact caller_region_contains_offset saves (regionValid (lower + 144) 48 (by omega)) _ (by
        change savedOffset i + j < 48
        have hi := i.isLt
        unfold savedOffset
        omega)
    have noAlias (off n : Nat) (ordered : off + n ≤ lower + 144) (h : (regionSlice whole off n).Contains p) : False :=
      regionSlices_disjoint whole off n (lower + 144) 48 valid ordered (fits _ _ (by omega)) p ⟨h, inSaves⟩
    exact writesPreserved p (noAlias 0 _ (by omega)) (noAlias (lower + 96) 32 (by omega))
      (noAlias (lower + 8) 88 (by omega)) (noAlias lower 8 (by omega))
      (fun hit => g.stackMac p ⟨inside (lower + 144) 48 (by omega) p inSaves, hit⟩)
  have midLoaded : (x86Finish os fast).Loaded base body.afterInner.mem.read := by
    intro j hj
    let p := base + BitVec.ofNat 64 j
    have code := caller_region_contains_offset (profileFinishText fast os base) g.helperValid j hj
    have off : ¬ whole.Contains p := fun h => g.stackHelper p ⟨h, code⟩
    have keep := body.innerResult.frame p
      (by rw [firstDest]; exact fun h => off (inside (lower + 96) 32 (by omega) p h))
      (by rw [firstStack]; exact fun h => off (inside 0 _ nestedFits p h))
    have pushSafe : ¬ push.Contains p := fun h => off (inside lower 8 (by omega) p h)
    have saveSafe : ¬ saves.Contains p := fun h => off (inside (lower + 144) 48 (by omega) p h)
    have initial := g.helperLoaded j hj
    calc
      body.afterInner.mem.read p = first.mem.read p := keep
      _ = start.mem.read p := atPush p pushSafe
      _ = s.mem.read p := atSaves p saveSafe
      _ = _ := initial
  have doneLoaded : (x86Finish os fast).Loaded base after.mem.read := by
    intro j hj
    let p := base + BitVec.ofNat 64 j
    have code := caller_region_contains_offset (profileFinishText fast os base) g.helperValid j hj
    exact (preserveOutside p (fun h => g.stackHelper p ⟨h, code⟩)
      (fun h => g.macHelper p ⟨h, code⟩)).trans (g.helperLoaded j hj)
  exact ⟨after, body, midLoaded, doneLoaded, preserveOutside, returnValue, saveValues⟩

end Crypto.HMACSHA256.X86_64
