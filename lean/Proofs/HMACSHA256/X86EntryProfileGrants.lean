import Proofs.HMACSHA256.X86EntryProfileResources

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem profile_entry_key_sha_text (fast : Bool) (os : System) (base : Val) :
    profileSHAText fast os (routineAddress base key) = profileEntrySHAText fast os base := by
  unfold profileSHAText profileEntrySHAText
  rw [profile_entry_key_sha]
  cases fast <;> rfl

theorem profile_entry_key_grants {fast : Bool} {os : System} {base : Val} {s called : Cpu}
    {input message : ByteList} {kn mn capacity : Nat} {authority : Authority}
    (g : ProfileEntryCaller fast os base s input message kn mn capacity authority)
    (pc : called.rip = routineAddress base key) (live : called.ms = none) (df : called.flags.df = false)
    (src : called.regs.get .rdi = s.regs.get .rdi) (dst : called.regs.get .rsi = (entryKeyBlock s).base)
    (sp : called.regs.get .rsp = s.regs.get .rsp - 128#64)
    (link : called.mem.readSize .q (called.regs.get .rsp) = routineAddress base entry + 0x45#64)
    (outside : ∀ p, ¬ (profileEntryWorkspace fast s).Contains p → called.mem.read p = s.mem.read p) :
    ProfileKeyCaller fast os (routineAddress base key) called input kn authority := by
  let n := profileEntryFrameBytes fast
  let stack := profileEntryWorkspace fast s
  have min := profile_entry_frame_min fast
  have min : 128 ≤ n := min
  have reserve : profileKeyFrameBytes fast + 128 ≤ n := profile_entry_key_fits fast
  have bytes : stack.bytes = n := rfl
  have avail : n ≤ (s.regs.get .rsp).toNat := g.available
  have valid : stack.Valid := stackRegion_valid _ _ avail
  have subset (off bytes : Nat) (h : off + bytes ≤ n) (p : Val)
      (inside : (regionSlice stack off bytes).Contains p) : stack.Contains p :=
    regionSlice_inside _ _ _ valid h p inside
  have keyStack := profile_entry_key_frame_slice fast s called sp
  have srcRegion : keyInput called kn = entryInputKey s kn := by simp only [keyInput, entryInputKey, src]
  have dstRegion : keyOutput called = entryKeyBlock s := by
    unfold keyOutput
    rw [dst, entryKeyBlock, entry_slice s 704 64 (by decide)]
  have linkRegion : keyReturn called = entryHelperReturn s := by
    unfold keyReturn
    rw [sp, entryHelperReturn, entry_slice s 696 8 (by decide)]
  have dstSlice := profile_entry_key_block_slice fast s
  have linkSlice := profile_entry_helper_return_slice fast s
  have keyIn (p : Val) (h : (profileKeyFrame fast called).Contains p) : stack.Contains p :=
    subset _ _ (by omega) p (keyStack ▸ h)
  have dstIn (p : Val) (h : (keyOutput called).Contains p) : stack.Contains p :=
    subset _ _ (by omega) p (dstSlice ▸ (dstRegion ▸ h))
  have linkIn (p : Val) (h : (keyReturn called).Contains p) : stack.Contains p :=
    subset _ _ (by omega) p (linkSlice ▸ (linkRegion ▸ h))
  have align := g.aligned
  have shaText := profile_entry_key_sha_text fast os base
  refine {
    layout := g.keyLayout
    accessible := g.keyFits
    sizeBound := g.keySize
    lengthBound := g.keyLength
    encoded := ?_
    pc := pc
    live := live
    direction := df
    available := ?_
    aligned := ?_
    inputAligned := src.symm ▸ g.keyAligned
    outputAligned := ?_
    inputValid := srcRegion.symm ▸ g.keyValid
    outputValid := dstRegion.symm ▸ dstSlice ▸ regionSlice_valid _ _ _ valid (by rw [bytes]; omega)
    returnValid := linkRegion.symm ▸ linkSlice ▸ regionSlice_valid _ _ _ valid (by rw [bytes]; omega)
    keyValid := g.keyTextValid
    shaValid := shaText.symm ▸ g.shaTextValid
    stackInput := fun p h => g.stackKey p ⟨keyIn p h.1, srcRegion ▸ h.2⟩
    stackOutput := ?_
    stackKey := fun p h => g.stackText p (keyIn p h.1) (.inr (.inl h.2))
    stackSHA := fun p h => g.stackText p (keyIn p h.1) (.inr (.inr (.inr (shaText ▸ h.2))))
    outputInput := fun p h => g.stackKey p ⟨dstIn p h.1, srcRegion ▸ h.2⟩
    outputKey := fun p h => g.stackText p (dstIn p h.1) (.inr (.inl h.2))
    outputSHA := fun p h => g.stackText p (dstIn p h.1) (.inr (.inr (.inr (shaText ▸ h.2))))
    returnOutput := ?_
    keyLoaded := ?_
    shaBaseAligned := (profile_entry_key_sha fast os base).symm ▸ g.shaAligned
    shaLoaded := ?_
    keyExecute := fun p h => ⟨g.codeCanonical p (.inr (.inl h)), g.execute p (.inr (.inl h))⟩
    shaRead := fun p h => ⟨g.codeCanonical p (.inr (.inr (.inr (shaText ▸ h)))), g.shaRead p (shaText ▸ h)⟩
    shaExecute := fun p h => ⟨g.codeCanonical p (.inr (.inr (.inr (shaText ▸ h)))), g.execute p (.inr (.inr (.inr (shaText ▸ h))))⟩
    inputRead := fun p h => ⟨g.keyCanonical p (srcRegion ▸ h), g.keyRead p (srcRegion ▸ h)⟩
    outputWrite := fun p h => ⟨g.stackCanonical p (dstIn p h), g.stackWrite p (dstIn p h)⟩
    stackRead := fun p h => ⟨g.stackCanonical p (keyIn p h), g.stackRead p (keyIn p h)⟩
    stackWrite := fun p h => ⟨g.stackCanonical p (keyIn p h), g.stackWrite p (keyIn p h)⟩
    returnRead := fun p h => ⟨g.stackCanonical p (linkIn p h), g.stackRead p (linkIn p h)⟩
    returnCanonical := ?_ }
  · rw [src]
    refine g.encodedKey.preserved g.keyLayout g.keyFits g.keyValid ?_
    intro p h
    exact congrArg (fun v => some (none, v)) (outside p (fun q => g.stackKey p ⟨q,h⟩))
  · rw [sp, BitVec.toNat_sub_of_le (by change 128 ≤ (s.regs.get .rsp).toNat; omega)]
    change _ ≤ (s.regs.get .rsp).toNat - 128
    omega
  · rw [sp, BitVec.toNat_sub_of_le (by change 128 ≤ (s.regs.get .rsp).toNat; omega)]
    change ((s.regs.get .rsp).toNat - 128) % 16 = 8
    omega
  · rw [dst, entryKeyBlock, entry_slice s 704 64 (by decide)]
    change ((s.regs.get .rsp - 120#64).toNat % 8) = 0
    rw [BitVec.toNat_sub_of_le (by change 120 ≤ (s.regs.get .rsp).toNat; omega)]
    change ((s.regs.get .rsp).toNat - 120) % 8 = 0
    omega
  · rw [← keyStack, dstRegion, ← dstSlice]
    exact regionSlices_disjoint stack (n - (profileKeyFrameBytes fast + 128)) (profileKeyFrameBytes fast)
      (n - 120) 64 valid (by omega) (by rw [bytes]; omega)
  · rw [linkRegion, ← linkSlice, dstRegion, ← dstSlice]
    exact regionSlices_disjoint stack (n - 128) 8 (n - 120) 64 valid
      (by omega) (by rw [bytes]; omega)
  · intro i hi
    have h := caller_region_contains_offset _ g.keyTextValid i hi
    exact (outside _ (fun p => g.stackText _ p (.inr (.inl h)))).trans (g.keyLoaded i hi)
  · rw [profile_entry_key_sha]
    have b : (profileEntrySHAText fast os base).base = profileEntrySHA fast os base := by cases fast <;> rfl
    have same (i : Nat) (hi : i < (profileEntrySHAText fast os base).bytes) :
        called.mem.read (profileEntrySHA fast os base + BitVec.ofNat 64 i) =
          s.mem.read (profileEntrySHA fast os base + BitVec.ofNat 64 i) :=
      outside _ (fun p => g.stackText _ p (.inr (.inr (.inr (by simpa only [b] using caller_region_contains_offset _ g.shaTextValid i hi)))))
    cases fast
    · exact fun i hi => (same i hi).trans (g.shaLoaded i hi)
    · exact fun i hi => (same i hi).trans (g.shaLoaded i hi)
  · rw [link]
    apply g.codeCanonical _ ∘ Or.inl
    exact caller_region_contains_offset (entryImage base) g.entryTextValid 0x45 (show 0x45 < entry.image.size by decide +kernel)


private theorem sha_executable_fits (fast : Bool) :
    finishSHACodeBytes fast ≤ (finishSHAImage fast 0).bytes := by cases fast <;> decide +kernel

private theorem sha_image_nonempty (fast : Bool) :
    0 < (finishSHAImage fast 0).bytes := by cases fast <;> decide +kernel

private theorem finish_links_fit (fast : Bool) (os : System) :
    0xaf < (FinishProfile.x86Finish os fast).image.size := by cases fast <;> cases os <;> decide +kernel

private theorem entry_finish_links_canonical {fast : Bool} {os : System} {base : Val} {s : Cpu}
    {input message : ByteList} {kn mn capacity : Nat} {authority : Authority}
    (g : ProfileEntryCaller fast os base s input message kn mn capacity authority) :
    canonical (routineAddress base finish + 0x21#64) = true ∧
      canonical (routineAddress base finish + 0xaf#64) = true := by
  let region := profileEntryFinishText fast os base
  have fit : 0xaf < region.bytes := finish_links_fit fast os
  have canonicalAt (n : Nat) (bound : n < region.bytes) : canonical (region.base + BitVec.ofNat 64 n) = true :=
    g.codeCanonical _ (.inr (.inr (.inl (caller_region_contains_offset region g.finishTextValid n bound))))
  exact ⟨canonicalAt 0x21 (by omega), canonicalAt 0xaf fit⟩

theorem profile_entry_finish_grants {fast : Bool} {os : System} {base : Val} {s called : Cpu}
    {input message : ByteList} {kn mn capacity : Nat} {authority : Authority}
    (g : ProfileEntryCaller fast os base s input message kn mn capacity authority)
    (room : hmacScratchRequired message ≤ capacity)
    (typed : EncodedByteList (byteView called.mem) (called.regs.get .rdi) (hmacInner message (hmacKey input) capacity))
    (keyAt : ∀ i : Fin 64, called.mem.read (called.regs.get .rsi + BitVec.ofNat 64 i.val) = (hmacKey input)[i.val].toBitVec)
    (pc : called.rip = routineAddress base finish) (live : called.ms = none) (df : called.flags.df = false)
    (src : called.regs.get .rdi = s.regs.get .rdx + 8#64)
    (key : called.regs.get .rsi = (entryKeyBlock s).base) (dst : called.regs.get .rdx = s.regs.get .rcx)
    (sp : called.regs.get .rsp = s.regs.get .rsp - 128#64)
    (link : called.mem.readSize .q (called.regs.get .rsp) = routineAddress base entry + 0xfb#64)
    (same : ∀ p, ProfileEntryImages fast os base p → called.mem.read p = s.mem.read p) :
    ProfileFinishCaller fast os (routineAddress base finish) called (hmacInner message (hmacKey input) capacity)
      (hmacKey input) (capacity - 8) authority := by
  let n := profileEntryFrameBytes fast
  let stack := profileEntryWorkspace fast s
  let scratch := entryScratch s capacity
  let inner := hmacInner message (hmacKey input) capacity
  let frame := finishSHAFrameBytes fast + 192
  have min : 128 ≤ n := profile_entry_frame_min fast
  have span : n = frame + 128 := by unfold n frame profileEntryFrameBytes; omega
  have avail : n ≤ (s.regs.get .rsp).toNat := g.available
  have bytes : stack.bytes = n := rfl
  have valid : stack.Valid := stackRegion_valid _ _ avail
  have align := g.aligned
  have cap := g.capacitySize
  have capMin := g.capacityMin
  have length := g.messageLength
  have cut (off bytes : Nat) (h : off + bytes ≤ n) (p : Val)
      (inside : (regionSlice stack off bytes).Contains p) : stack.Contains p :=
    regionSlice_inside _ _ _ valid h p inside
  have nested := profile_entry_finish_frame_slice fast s called sp
  have srcRegion : finishInput called (capacity - 8) = regionSlice scratch 8 (capacity - 8) := by
    simp only [finishInput, src, regionSlice]
    rfl
  have keyRegion : finishKey called = entryKeyBlock s := by
    unfold finishKey
    rw [key, entryKeyBlock, entry_slice s 704 64 (by decide)]
  have dstRegion : finishMac called = entryMac s := by simp only [finishMac, entryMac, dst]
  have linkRegion : finishReturn called = entryHelperReturn s := by
    unfold finishReturn
    rw [sp, entryHelperReturn, entry_slice s 696 8 (by decide)]
  have keySlice := profile_entry_key_block_slice fast s
  have linkSlice := profile_entry_helper_return_slice fast s
  have stackIn (p : Val) (h : (profileFinishWorkspace fast called).Contains p) : stack.Contains p :=
    cut 0 frame (by omega) p (nested ▸ h)
  have keyIn (p : Val) (h : (finishKey called).Contains p) : stack.Contains p :=
    cut _ _ (by omega) p (keySlice ▸ (keyRegion ▸ h))
  have linkIn (p : Val) (h : (finishReturn called).Contains p) : stack.Contains p :=
    cut _ _ (by omega) p (linkSlice ▸ (linkRegion ▸ h))
  have inputIn (p : Val) (h : (finishInput called (capacity - 8)).Contains p) : scratch.Contains p :=
    regionSlice_inside _ _ _ g.scratchValid (by change 8 + (capacity - 8) ≤ capacity; omega) p (srcRegion ▸ h)
  have shaBase : (profileEntrySHAText fast os base).base = profileEntrySHA fast os base := by cases fast <;> rfl
  have shaBytes : (profileEntrySHAText fast os base).bytes = (finishSHAImage fast 0).bytes := by cases fast <;> rfl
  have shaAt (i : Nat) (hi : i < (profileEntrySHAText fast os base).bytes) :
      (profileEntrySHAText fast os base).Contains (profileEntrySHA fast os base + BitVec.ofNat 64 i) := by
    simpa only [shaBase] using caller_region_contains_offset _ g.shaTextValid i hi
  refine {
    layout := hmacInner_layout _ _ _ room
    accessible := Nat.le_refl _
    sizeBound := by change capacity - 8 < 2 ^ 64; omega
    lengthBound := by rw [hmacInner_length]; omega
    typed := typed
    keyAt := keyAt
    pc := pc
    live := live
    direction := df
    helperLoaded := fun i hi => (same _ (.inr (.inr (.inl
      (caller_region_contains_offset _ g.finishTextValid i hi))))).trans (g.finishLoaded i hi)
    shaLoaded := ?_
    shaAligned := g.shaAligned
    shaCanonical := g.codeCanonical _ (.inr (.inr (.inr (by
      have h := shaAt 0 (shaBytes.symm ▸ sha_image_nonempty fast)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h))))
    helperValid := g.finishTextValid
    helperExecutable := fun p h => ⟨g.execute p (.inr (.inr (.inl h))), g.codeCanonical p (.inr (.inr (.inl h)))⟩
    returnRead := fun p h => ⟨g.stackRead p (linkIn p h), g.stackCanonical p (linkIn p h)⟩
    stackHelper := fun p h => g.stackText p (stackIn p h.1) (.inr (.inr (.inl h.2)))
    macHelper := fun p h => g.macText p (dstRegion ▸ h.1) (.inr (.inr (.inl h.2)))
    keyAligned := ?_
    macAligned := dst.symm ▸ g.macAligned
    available := ?_
    aligned := ?_
    inputAligned := ?_
    inputValid := srcRegion.symm ▸ regionSlice_valid _ _ _ g.scratchValid (by change 8 + (capacity - 8) ≤ capacity; omega)
    keyValid := keyRegion.symm ▸ keySlice ▸ regionSlice_valid _ _ _ valid (by rw [bytes]; omega)
    macValid := dstRegion.symm ▸ g.macValid
    imageValid := g.shaTextValid
    returnValid := linkRegion.symm ▸ linkSlice ▸ regionSlice_valid _ _ _ valid (by rw [bytes]; omega)
    stackInput := fun p h => g.stackScratch p ⟨stackIn p h.1, inputIn p h.2⟩
    stackKey := ?_
    stackMac := fun p h => g.stackMac p ⟨stackIn p h.1, dstRegion ▸ h.2⟩
    stackImage := fun p h => g.stackText p (stackIn p h.1) (.inr (.inr (.inr h.2)))
    returnMac := fun p h => g.stackMac p ⟨linkIn p h.1, dstRegion ▸ h.2⟩
    macInput := fun p h => g.scratchMac p ⟨inputIn p h.2, dstRegion ▸ h.1⟩
    macKey := fun p h => g.stackMac p ⟨keyIn p h.2, dstRegion ▸ h.1⟩
    macImage := fun p h => g.macText p (dstRegion ▸ h.1) (.inr (.inr (.inr h.2)))
    inputCanonical := fun p h => g.scratchCanonical p (inputIn p h)
    keyCanonical := fun p h => g.stackCanonical p (keyIn p h)
    macCanonical := fun p h => g.macCanonical p (dstRegion ▸ h)
    stackCanonical := fun p h => g.stackCanonical p (stackIn p h)
    codeCanonical := fun p h => g.codeCanonical p (.inr (.inr (.inr h)))
    returnCanonical := ?_
    innerLinkCanonical := (entry_finish_links_canonical g).1
    outerLinkCanonical := (entry_finish_links_canonical g).2
    inputRead := fun p h => g.scratchRead p (inputIn p h)
    keyRead := fun p h => g.stackRead p (keyIn p h)
    macWrite := fun p h => g.macWrite p (dstRegion ▸ h)
    stackRead := fun p h => g.stackRead p (stackIn p h)
    stackWrite := fun p h => g.stackWrite p (stackIn p h)
    imageRead := g.shaRead
    shaExecutable := ?_ }
  · change finishSHALoaded fast (profileEntrySHA fast os base) called
    cases fast
    · exact fun i hi => (same _ (.inr (.inr (.inr (shaAt i hi))))).trans (g.shaLoaded i hi)
    · exact fun i hi => (same _ (.inr (.inr (.inr (shaAt i hi))))).trans (g.shaLoaded i hi)
  · rw [key, entryKeyBlock, entry_slice s 704 64 (by decide)]
    change (s.regs.get .rsp - 120#64).toNat % 8 = 0
    rw [BitVec.toNat_sub_of_le (by change 120 ≤ (s.regs.get .rsp).toNat; omega)]
    change ((s.regs.get .rsp).toNat - 120) % 8 = 0
    omega
  · rw [sp, BitVec.toNat_sub_of_le (by change 128 ≤ (s.regs.get .rsp).toNat; omega)]
    change frame ≤ (s.regs.get .rsp).toNat - 128
    omega
  · rw [sp, BitVec.toNat_sub_of_le (by change 128 ≤ (s.regs.get .rsp).toNat; omega)]
    change ((s.regs.get .rsp).toNat - 128) % 16 = 8
    omega
  · rw [src, BitVec.toNat_add]
    change ((s.regs.get .rdx).toNat + 8) % 2 ^ 64 % 8 = 0
    have := g.scratchAligned
    omega
  · rw [← nested, keyRegion, ← keySlice]
    exact regionSlices_disjoint stack 0 frame (n - 120) 64 valid (by omega) (by rw [bytes]; omega)
  · rw [link]
    apply g.codeCanonical _ ∘ Or.inl
    exact caller_region_contains_offset (entryImage base) g.entryTextValid 0xfb (show 0xfb < entry.image.size by decide +kernel)
  · intro i hi
    exact g.execute _ (.inr (.inr (.inr (shaAt i (Nat.lt_of_lt_of_le hi (shaBytes.symm ▸ sha_executable_fits fast))))))

end Crypto.HMACSHA256.X86_64
