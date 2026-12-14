import Proofs.HKDFSHA256.X86ExpandProfileGrants

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

private theorem sha_code_inside (fast : Bool) :
    finishSHACodeBytes fast ≤ (finishSHAImage fast 0).bytes := by cases fast <;> decide +kernel

private theorem sha_base_eq (fast : Bool) (p : Val) :
    (finishSHAImage fast p).bytes = (finishSHAImage fast 0).bytes := by cases fast <;> rfl

theorem ProfileExpandCaller.finish_resources {fast os base au s b prk info length}
    (g : ProfileExpandCaller fast os base au s b prk info length) {called : Cpu}
    (inner : ByteList) (k0 : HmacKeyBlock) (layout : inner.WellFormed)
    (fits : inner.size ≤ b.scratch.bytes - 8) (count : inner.bytes.size < 2^61)
    (typed : EncodedByteList (byteView called.mem) (called.regs.get .rdi) inner)
    (keyAt : ∀ i : Fin 64, called.mem.read (called.regs.get .rsi + BitVec.ofNat 64 i.val) = k0[i.val].toBitVec)
    (pc : called.rip = routineAddress base finish) (live : called.ms = none) (df : called.flags.df = false)
    (src : called.regs.get .rdi = b.scratch.base + 8#64)
    (kp : called.regs.get .rsi = localStack s) (dst : called.regs.get .rdx = localStack s + 64#64)
    (sp : called.regs.get .rsp = s.regs.get .rsp - 160#64)
    (link : called.mem.readSize .q (called.regs.get .rsp) = routineAddress base expand + 0x199#64)
    (same : ∀ p, expandProfileCode fast os base p → called.mem.read p = s.mem.read p) :
    ProfileFinishCaller fast os (routineAddress base finish) called inner k0 (b.scratch.bytes - 8) au ∧
    NestedScope (profileFinishScope fast os (routineAddress base finish) called (b.scratch.bytes - 8))
      (expandProfileScope fast os base b s) := by
  let depth := expandCalleeSpan fast
  let l := g.localMemory
  have space := g.call_stack sp
  have capMin := g.data.scratchMin
  have capMax := g.data.scratchSize
  have footprint : profileFinishWorkspace fast called = regionSlice b.stack 0 depth := by
    rw [l.stack_slice 0 depth (Nat.zero_le _)]
    unfold profileFinishWorkspace Crypto.HMACSHA256.stackRegion
    rw [sp, BitVec.sub_sub, ← BitVec.ofNat_add]
    simp [depth, expandCalleeSpan, Nat.add_comm]
  have inp : finishInput called (b.scratch.bytes - 8) = regionSlice b.scratch 8 (b.scratch.bytes - 8) := by
    simp [finishInput, regionSlice, src]
  have kb : finishKey called = regionSlice b.stack (depth + 8) 64 := by
    rw [l.top_slice 8 64 (by decide)]
    simp [finishKey, kp, localStack]
  have mac : finishMac called = regionSlice b.stack (depth + 72) 32 := by
    rw [l.top_slice 72 32 (by decide)]
    simp only [finishMac, dst, localStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have ret : finishReturn called = regionSlice b.stack depth 8 := by
    rw [show depth = expandCalleeSpan fast + 0 from rfl, l.top_slice 0 8 (by decide)]
    simp [finishReturn, sp]
  have insideInput (p : Val) (h : (finishInput called (b.scratch.bytes - 8)).Contains p) : b.scratch.Contains p :=
    regionSlice_inside _ _ _ g.valid.scratch (by omega) p (inp ▸ h)
  have insideKey (p : Val) (h : (finishKey called).Contains p) : b.stack.Contains p ∧ ¬ (returnSlot s).Contains p :=
    g.stack_before_return (by unfold depth; omega) (kb ▸ h)
  have insideMac (p : Val) (h : (finishMac called).Contains p) : b.stack.Contains p ∧ ¬ (returnSlot s).Contains p :=
    g.stack_before_return (by unfold depth; omega) (mac ▸ h)
  have insideReturn (p : Val) (h : (finishReturn called).Contains p) : b.stack.Contains p ∧ ¬ (returnSlot s).Contains p :=
    g.stack_before_return (by unfold depth; omega) (ret ▸ h)
  have insideWork (p : Val) (h : (profileFinishWorkspace fast called).Contains p) : b.stack.Contains p ∧ ¬ (returnSlot s).Contains p :=
    g.stack_before_return (by unfold depth; omega) (footprint ▸ h)
  have shaBase : (expandProfileSHAText fast os base).base = expandProfileSHA fast os base := by cases fast <;> rfl
  have shaAt (i : Nat) (hi : i < (expandProfileSHAText fast os base).bytes) :
      (expandProfileSHAText fast os base).Contains (expandProfileSHA fast os base + BitVec.ofNat 64 i) := by
    simpa only [shaBase] using caller_region_contains_offset _ g.shaValid i hi
  have shaCode (i : Nat) (hi : i < finishSHACodeBytes fast) :
      (expandProfileSHAText fast os base).Contains (expandProfileSHA fast os base + BitVec.ofNat 64 i) :=
    shaAt i (hi.trans_le (by unfold expandProfileSHAText; rw [sha_base_eq]; exact sha_code_inside fast))
  have finishAt (i : Nat) (hi : i < (Crypto.HMACSHA256.FinishProfile.x86Finish os fast).image.size) :
      (expandProfileFinishText fast os base).Contains (routineAddress base finish + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ g.finishValid i hi
  have separate (off n off' n' : Nat) (le : off + n ≤ off') (top : off' + n' ≤ depth + 168) :
      (regionSlice b.stack off n).Disjoint (regionSlice b.stack off' n') := by
    apply regionSlices_disjoint _ _ _ _ _ g.valid.stack le
    rw [l.stack_bytes]
    exact top
  have canonicalSHA : canonical (expandProfileSHA fast os base) = true := by
    have h := shaCode 0 (by cases fast <;> decide +kernel)
    exact g.code_canonical (.inr (.inr (.inr (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h))))
  have aligned := l.local_aligned
  refine ⟨?_, ?_⟩
  · refine {
      layout := layout
      accessible := fits
      sizeBound := Nat.lt_of_le_of_lt (fits.trans (Nat.sub_le _ _)) capMax
      lengthBound := count
      typed := typed
      keyAt := keyAt
      pc := pc
      live := live
      direction := df
      helperLoaded := fun i hi => (same _ (.inr (.inr (.inl (finishAt i hi))))).trans (g.finishLoaded i hi)
      shaLoaded := ?_
      shaAligned := g.shaAligned
      shaCanonical := canonicalSHA
      helperValid := g.finishValid
      helperExecutable := fun p h => ⟨g.execute p (.inr (.inr (.inl h))), g.code_canonical (.inr (.inr (.inl h)))⟩
      returnRead := fun p h => ⟨g.readableStack p (insideReturn p h).1, l.stack_canonical (insideReturn p h).1⟩
      stackHelper := fun p h => g.workspace_no_code (insideWork p h.1).1 (.inr (.inr (.inl h.2)))
      macHelper := fun p h => g.workspace_no_code (insideMac p h.1).1 (.inr (.inr (.inl h.2)))
      keyAligned := by rw [kp]; omega
      macAligned := by rw [dst, BitVec.toNat_add]; change ((localStack s).toNat + 64) % 2^64 % 8 = 0; omega
      available := space.2.2
      aligned := space.2.1
      inputAligned := by rw [src, BitVec.toNat_add]; change (b.scratch.base.toNat + 8) % 2^64 % 8 = 0
                         have := g.scratchAligned
                         omega
      inputValid := inp.symm ▸ regionSlice_valid _ _ _ g.valid.scratch (by omega)
      keyValid := kb.symm ▸ l.slice_valid _ _ (by unfold depth; omega)
      macValid := mac.symm ▸ l.slice_valid _ _ (by unfold depth; omega)
      imageValid := g.shaValid
      returnValid := ret.symm ▸ l.slice_valid _ _ (by unfold depth; omega)
      stackInput := fun p h => g.valid.stackScratch p ⟨(insideWork p h.1).1, insideInput p h.2⟩
      stackKey := fun p h => separate 0 depth (depth + 8) 64 (by omega) (by omega) p ⟨footprint ▸ h.1, kb ▸ h.2⟩
      stackMac := fun p h => separate 0 depth (depth + 72) 32 (by omega) (by omega) p ⟨footprint ▸ h.1, mac ▸ h.2⟩
      stackImage := fun p h => g.workspace_no_code (insideWork p h.1).1 (.inr (.inr (.inr h.2)))
      returnMac := fun p h => separate depth 8 (depth + 72) 32 (by omega) (by omega) p ⟨ret ▸ h.1, mac ▸ h.2⟩
      macInput := fun p h => g.valid.stackScratch p ⟨(insideMac p h.1).1, insideInput p h.2⟩
      macKey := fun p h => separate (depth + 8) 64 (depth + 72) 32 (by omega) (by omega) p ⟨kb ▸ h.2, mac ▸ h.1⟩
      macImage := fun p h => g.workspace_no_code (insideMac p h.1).1 (.inr (.inr (.inr h.2)))
      inputCanonical := fun p h => g.canonicalBuffers p (.inr (.inl (insideInput p h)))
      keyCanonical := fun p h => l.stack_canonical (insideKey p h).1
      macCanonical := fun p h => l.stack_canonical (insideMac p h).1
      stackCanonical := fun p h => l.stack_canonical (insideWork p h).1
      codeCanonical := fun _ h => g.code_canonical (.inr (.inr (.inr h)))
      returnCanonical := by
        rw [link]
        exact g.code_canonical (.inl (caller_region_contains_offset _ g.expandValid 0x199
          (show 0x199 < expand.image.size by decide +kernel)))
      innerLinkCanonical := g.code_canonical (.inr (.inr (.inl (finishAt 0x21 (by cases fast <;> cases os <;> decide +kernel)))))
      outerLinkCanonical := g.code_canonical (.inr (.inr (.inl (finishAt 0xaf (by cases fast <;> cases os <;> decide +kernel)))))
      inputRead := fun p h => g.readableScratch p (insideInput p h)
      keyRead := fun p h => g.readableStack p (insideKey p h).1
      macWrite := fun p h => g.writableStack p (insideMac p h).1 (insideMac p h).2
      stackRead := fun p h => g.readableStack p (insideWork p h).1
      stackWrite := fun p h => g.writableStack p (insideWork p h).1 (insideWork p h).2
      imageRead := g.readableSHA
      shaExecutable := fun i hi => g.execute _ (.inr (.inr (.inr (shaCode i hi)))) }
    change finishSHALoaded fast (expandProfileSHA fast os base) called
    cases fast
    · exact fun i hi => (same _ (.inr (.inr (.inr (shaAt i hi))))).trans (g.shaLoaded i hi)
    · exact fun i hi => (same _ (.inr (.inr (.inr (shaAt i hi))))).trans (g.shaLoaded i hi)
  · refine ⟨?_, ?_⟩
    · intro p h
      rcases h with ((input | key | retHit | helper | sha) | stack | macHit)
      · exact .inr (.inl (insideInput p input))
      · exact .inr (.inr (.inr (insideKey p key)))
      · exact .inr (.inr (.inr (insideReturn p retHit)))
      · exact .inl (.inl (.inl (.inr (.inr (.inl helper)))))
      · exact .inl (.inl (.inl (.inr (.inr (.inr sha)))))
      · exact .inr (.inr (.inr (insideWork p stack)))
      · exact .inr (.inr (.inr (insideMac p macHit)))
    · intro p h
      exact .inr (.inr (h.elim (insideWork p) (insideMac p)))

end Crypto.HKDFSHA256.X86_64
