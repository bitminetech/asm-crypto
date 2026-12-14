import Proofs.HKDFSHA256.X86ExpandExecution
import Proofs.HMACSHA256.X86EntryProfileSchedule
import Models.HKDFExpandProfiles

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion)
open Crypto.HMACSHA256.X86_64
open Crypto.HMACSHA256.KeyProfile (System)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

def expandCalleeSpan (fast : Bool) : Nat := finishSHAFrameBytes fast + 192

def expandProfileSHA (fast : Bool) (os : System) (base : Val) : Val :=
  Crypto.HMACSHA256.FinishProfile.x86SHATarget os fast (routineAddress base finish)

def expandProfileKeyText (fast : Bool) (os : System) (base : Val) : Region :=
  profileKeyText fast os (routineAddress base key)

def expandProfileFinishText (fast : Bool) (os : System) (base : Val) : Region :=
  profileFinishText fast os (routineAddress base finish)

def expandProfileSHAText (fast : Bool) (os : System) (base : Val) : Region :=
  finishSHAImage fast (expandProfileSHA fast os base)

def expandProfileCode (fast : Bool) (os : System) (base p : Val) : Prop :=
  (expandImage base).Contains p ∨ (expandProfileKeyText fast os base).Contains p ∨
    (expandProfileFinishText fast os base).Contains p ∨ (expandProfileSHAText fast os base).Contains p

theorem expand_profile_key_sha (fast : Bool) (os : System) (base : Val) :
    relocatedKeyTarget os fast (routineAddress base key) = expandProfileSHA fast os base := by
  unfold relocatedKeyTarget expandProfileSHA Crypto.HMACSHA256.FinishProfile.x86SHATarget routineAddress
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_add, ← BitVec.ofInt_add, ExpandProfile.x86SharedSHA]

def expandProfileScope (fast : Bool) (os : System) (base : Val) (b : ExpandBuffers) (s : Cpu) : BorrowScope where
  shared p := (b.scope (expandProfileCode fast os base)).shared p ∨ (returnSlot s).Contains p
  exclusive p := b.scratch.Contains p ∨ b.output.Contains p ∨ (b.stack.Contains p ∧ ¬ (returnSlot s).Contains p)

def expandProfileAuthority (fast : Bool) (os : System) (base : Val) (b : ExpandBuffers) (s : Cpu)
    (au : Authority) : Authority :=
  let scope := expandProfileScope fast os base b s
  ⟨fun p => au.readable p ∧ scope.protected p, fun p => au.writable p ∧ scope.exclusive p,
    fun p => au.executable p ∧ scope.protected p⟩

structure ProfileExpandCaller (fast : Bool) (os : System) (base : Val) (au : Authority) (s : Cpu)
    (b : ExpandBuffers) (prk info : ByteList) (length : Nat) : Prop where
  buffers : b = expandBuffersWith (expandCalleeSpan fast) s b.prk.bytes b.info.bytes b.scratch.bytes b.output.bytes
  data : ExpandData b (byteView s.mem) prk info length
  valid : b.Valid (expandProfileCode fast os base)
  stackAvailable : expandCalleeSpan fast + 160 ≤ (s.regs.get .rsp).toNat
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  prkAligned : b.prk.base.toNat % 8 = 0
  infoAligned : b.info.base.toNat % 8 = 0
  lengthAligned : b.length.toNat % 8 = 0
  scratchAligned : b.scratch.base.toNat % 8 = 0
  outputAligned : b.output.base.toNat % 8 = 0
  pc : s.rip = routineAddress base expand
  live : s.ms = none
  direction : s.flags.df = false
  returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  loaded : expand.Loaded (routineAddress base expand) s.mem.read
  keyLoaded : (Crypto.HMACSHA256.KeyProfile.x86Key os fast).Loaded (routineAddress base key) s.mem.read
  finishLoaded : (Crypto.HMACSHA256.FinishProfile.x86Finish os fast).Loaded (routineAddress base finish) s.mem.read
  shaLoaded : finishSHALoaded fast (expandProfileSHA fast os base) s
  expandValid : (expandImage base).Valid
  keyValid : (expandProfileKeyText fast os base).Valid
  finishValid : (expandProfileFinishText fast os base).Valid
  shaValid : (expandProfileSHAText fast os base).Valid
  shaAligned : (expandProfileSHA fast os base).toNat % 16 = 0
  canonicalBuffers : ∀ p, (b.scope (expandProfileCode fast os base)).protected p → canonical p = true
  execute : ∀ p, expandProfileCode fast os base p → au.executable p
  readablePrk : ∀ p, b.prk.Contains p → au.readable p
  readableInfo : ∀ p, b.info.Contains p → au.readable p
  readableLength : ∀ p, b.lengthRegion.Contains p → au.readable p
  readableScratch : ∀ p, b.scratch.Contains p → au.readable p
  writableScratch : ∀ p, b.scratch.Contains p → au.writable p
  readableOutputSize : ∀ p, (⟨b.output.base,8⟩ : Region).Contains p → au.readable p
  writableOutput : ∀ p, b.output.Contains p → au.writable p
  readableStack : ∀ p, b.stack.Contains p → au.readable p
  writableStack : ∀ p, b.stack.Contains p → ¬ (returnSlot s).Contains p → au.writable p
  readableSHA : ∀ p, (expandProfileSHAText fast os base).Contains p → au.readable p

theorem ProfileExpandCaller.localMemory {fast os base au s b prk info length}
    (g : ProfileExpandCaller fast os base au s b prk info length) :
    ExpandLocalCall base (expandProfileAuthority fast os base b s au) s b prk info length
      (expandCalleeSpan fast) (expandProfileCode fast os base) := by
  have e := congrArg ExpandBuffers.stack g.buffers
  change b.stack = ⟨s.regs.get .rsp - BitVec.ofNat 64 (expandCalleeSpan fast + 160), expandCalleeSpan fast + 168⟩ at e
  have count : b.stack.bytes = expandCalleeSpan fast + 168 := congrArg Region.bytes e
  have slot : returnSlot s = regionSlice b.stack (expandCalleeSpan fast + 160) 8 := by
    rw [e]
    simp [returnSlot, regionSlice, BitVec.sub_add_cancel]
  have slotIn (p : Val) (h : (returnSlot s).Contains p) : b.stack.Contains p :=
    regionSlice_inside _ _ _ g.valid.stack (count.symm ▸ (by omega)) p (slot ▸ h)
  refine ⟨g.buffers, g.data, g.valid, g.stackAvailable, g.stackAligned, g.prkAligned, g.infoAligned,
    g.lengthAligned, g.scratchAligned, g.outputAligned, g.pc, g.live, g.direction, g.returnTarget,
    g.loaded, ?_, g.canonicalBuffers, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hit : (expandImage base).Contains _ := caller_region_contains_offset _ g.expandValid j hj
    have code : expandProfileCode fast os base _ := .inl hit
    exact ⟨g.canonicalBuffers _ (.inl (.inl code)), ⟨g.execute _ code, .inl (.inl (.inl code))⟩,
      fun h => g.valid.codeReadOnly _ code (h.2.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ And.left)))⟩
  · intro p h
    exact ⟨g.readablePrk p h, .inl (.inl (.inr (.inl h)))⟩
  · intro p h
    exact ⟨g.readableInfo p h, .inl (.inl (.inr (.inr (.inl h))))⟩
  · intro i hi
    have hit := caller_region_contains_offset b.lengthRegion g.valid.length i hi
    exact ⟨g.canonicalBuffers _ (.inl (.inr (.inr (.inr hit)))),
      g.readableLength _ hit, .inl (.inl (.inr (.inr (.inr hit))))⟩
  · intro p h
    exact ⟨g.readableScratch p h, .inr (.inl h)⟩
  · intro p h
    exact ⟨g.writableScratch p h, .inl h⟩
  · intro i hi
    have atHeader : (⟨b.output.base, 8⟩ : Region).Valid := by
      have valid := g.valid.output
      have := g.data.outputMin
      change b.output.base.toNat + 8 ≤ 2 ^ 64
      unfold Region.Valid at valid
      omega
    have hit := caller_region_contains_offset _ atHeader i hi
    have inside : b.output.Contains (b.output.base + BitVec.ofNat 64 i) :=
      caller_region_contains_offset _ g.valid.output i (hi.trans_le g.data.outputMin)
    exact ⟨g.canonicalBuffers _ (.inr (.inr (.inl inside))), g.readableOutputSize _ hit, .inr (.inr (.inl inside))⟩
  · intro p h
    exact ⟨g.writableOutput p h, .inr (.inl h)⟩
  · intro p h
    by_cases yes : (returnSlot s).Contains p
    · exact ⟨g.readableStack p h, .inl (.inr yes)⟩
    · exact ⟨g.readableStack p h, .inr (.inr (.inr ⟨h, yes⟩))⟩
  · intro p h off
    exact ⟨g.writableStack p h off, .inr (.inr ⟨h, off⟩)⟩
  · intro p h w
    rcases w.2 with scratch | output | ⟨_, away⟩
    · exact g.valid.stackScratch _ ⟨slotIn _ h, scratch⟩
    · exact g.valid.stackOutput _ ⟨slotIn _ h, output⟩
    · exact away h

theorem ProfileExpandCaller.code_canonical {fast os base au s b prk info length}
    (g : ProfileExpandCaller fast os base au s b prk info length) {p}
    (on : expandProfileCode fast os base p) : canonical p = true :=
  g.canonicalBuffers _ (.inl (.inl on))

theorem ProfileExpandCaller.workspace_no_code {fast os base au s b prk info length}
    (g : ProfileExpandCaller fast os base au s b prk info length) {p}
    (on : b.stack.Contains p) (code : expandProfileCode fast os base p) : False :=
  g.valid.codeReadOnly _ code (.inr (.inr on))

theorem ProfileExpandCaller.stack_before_return {fast os base au s b prk info length}
    (g : ProfileExpandCaller fast os base au s b prk info length) {off size p}
    (fits : off + size ≤ expandCalleeSpan fast + 160) (hit : (regionSlice b.stack off size).Contains p) :
    b.stack.Contains p ∧ ¬ (returnSlot s).Contains p := by
  have total := g.localMemory.stack_bytes
  refine ⟨g.localMemory.stack_inside off size (by omega) hit, ?_⟩
  rw [g.localMemory.return_slice]
  exact fun on => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ g.valid.stack fits
    (by rw [total]) _ ⟨hit, on⟩

theorem ProfileExpandCaller.call_stack {fast os base au s b prk info length}
    (g : ProfileExpandCaller fast os base au s b prk info length) {called : Cpu}
    (atCall : called.regs.get .rsp = s.regs.get .rsp - 160#64) :
    (called.regs.get .rsp).toNat = (s.regs.get .rsp).toNat - 160 ∧
    (called.regs.get .rsp).toNat % 16 = 8 ∧ expandCalleeSpan fast ≤ (called.regs.get .rsp).toNat := by
  have available := g.stackAvailable
  have align := g.stackAligned
  have eq : (called.regs.get .rsp).toNat = (s.regs.get .rsp).toNat - 160 := by
    rw [atCall, BitVec.toNat_sub_of_le (by change 160 ≤ (s.regs.get .rsp).toNat; omega)]
    rfl
  exact ⟨eq, by rw [eq]; omega, by rw [eq]; omega⟩

theorem expand_key_fits (fast : Bool) : profileKeyFrameBytes fast ≤ expandCalleeSpan fast := by
  cases fast <;> decide

theorem expand_profile_key_text (fast : Bool) (os : System) (base : Val) :
    profileSHAText fast os (routineAddress base key) = expandProfileSHAText fast os base := by
  unfold profileSHAText expandProfileSHAText
  rw [expand_profile_key_sha]
  cases fast <;> rfl

theorem ProfileExpandCaller.key_frame {fast os base au s b prk info length}
    (g : ProfileExpandCaller fast os base au s b prk info length) {called : Cpu}
    (atCall : called.regs.get .rsp = s.regs.get .rsp - 160#64) :
    regionSlice b.stack (expandCalleeSpan fast - profileKeyFrameBytes fast) (profileKeyFrameBytes fast) =
      profileKeyFrame fast called := by
  have fits := expand_key_fits fast
  rw [g.localMemory.stack_slice _ _ (by omega)]
  unfold profileKeyFrame Crypto.HMACSHA256.stackRegion
  rw [atCall, BitVec.sub_sub, ← BitVec.ofNat_add]
  rw [show expandCalleeSpan fast + 160 - (expandCalleeSpan fast - profileKeyFrameBytes fast) =
    160 + profileKeyFrameBytes fast by omega]

theorem ProfileExpandCaller.key_resources {fast os base au s b prk info length}
    (g : ProfileExpandCaller fast os base au s b prk info length) {called : Cpu}
    (pc : called.rip = routineAddress base key) (live : called.ms = none) (df : called.flags.df = false)
    (src : called.regs.get .rdi = b.prk.base) (dst : called.regs.get .rsi = localStack s)
    (sp : called.regs.get .rsp = s.regs.get .rsp - 160#64)
    (link : called.mem.readSize .q (called.regs.get .rsp) = routineAddress base expand + 0x6e#64)
    (outside : ∀ p, ¬ b.stack.Contains p → called.mem.read p = s.mem.read p) :
    ProfileKeyCaller fast os (routineAddress base key) called prk b.prk.bytes au ∧
    NestedScope (profileKeyScope fast os (routineAddress base key) called b.prk.bytes)
      (expandProfileScope fast os base b s) := by
  let depth := expandCalleeSpan fast
  have reserve := expand_key_fits fast
  let localCall := g.localMemory
  have srcRegion : keyInput called b.prk.bytes = b.prk := by
    unfold keyInput
    rw [src]
  have dstRegion : keyOutput called = regionSlice b.stack (depth + 8) 64 := by
    rw [localCall.top_slice 8 64 (by decide)]
    simp [keyOutput, localStack, dst]
  have linkRegion : keyReturn called = regionSlice b.stack depth 8 := by
    rw [show depth = expandCalleeSpan fast + 0 from rfl, localCall.top_slice 0 8 (by decide)]
    simp [keyReturn, sp]
  have keyStack := g.key_frame sp
  have keyIn (p : Val) (h : (profileKeyFrame fast called).Contains p) :
      b.stack.Contains p ∧ ¬ (returnSlot s).Contains p :=
    g.stack_before_return (by omega) (keyStack ▸ h)
  have dstIn (p : Val) (h : (keyOutput called).Contains p) :
      b.stack.Contains p ∧ ¬ (returnSlot s).Contains p :=
    g.stack_before_return (by dsimp [depth]; omega) (dstRegion ▸ h)
  have linkIn (p : Val) (h : (keyReturn called).Contains p) :
      b.stack.Contains p ∧ ¬ (returnSlot s).Contains p :=
    g.stack_before_return (by dsimp [depth]; omega) (linkRegion ▸ h)
  have stack := g.call_stack sp
  have shaText := expand_profile_key_text fast os base
  have available := g.stackAvailable
  have align := g.stackAligned
  refine ⟨?_, ?_⟩
  · refine {
      layout := g.data.prkLayout
      accessible := g.data.prkFits
      sizeBound := g.data.prkSize
      lengthBound := g.data.prkLength
      encoded := ?_
      pc := pc
      live := live
      direction := df
      available := reserve.trans stack.2.2
      aligned := stack.2.1
      inputAligned := src.symm ▸ g.prkAligned
      outputAligned := ?_
      inputValid := srcRegion.symm ▸ g.valid.prk
      outputValid := dstRegion.symm ▸ localCall.slice_valid _ _ (by dsimp [depth]; omega)
      returnValid := linkRegion.symm ▸ localCall.slice_valid _ _ (by dsimp [depth]; omega)
      keyValid := g.keyValid
      shaValid := shaText.symm ▸ g.shaValid
      stackInput := fun p h => g.valid.stackInput.1 p ⟨(keyIn p h.1).1, srcRegion ▸ h.2⟩
      stackOutput := ?_
      stackKey := fun p h => g.workspace_no_code (keyIn p h.1).1 (.inr (.inl h.2))
      stackSHA := fun p h => g.workspace_no_code (keyIn p h.1).1 (.inr (.inr (.inr (shaText ▸ h.2))))
      outputInput := fun p h => g.valid.stackInput.1 p ⟨(dstIn p h.1).1, srcRegion ▸ h.2⟩
      outputKey := fun p h => g.workspace_no_code (dstIn p h.1).1 (.inr (.inl h.2))
      outputSHA := fun p h => g.workspace_no_code (dstIn p h.1).1 (.inr (.inr (.inr (shaText ▸ h.2))))
      returnOutput := ?_
      keyLoaded := ?_
      shaBaseAligned := (expand_profile_key_sha fast os base).symm ▸ g.shaAligned
      shaLoaded := ?_
      keyExecute := fun p h => ⟨g.code_canonical (.inr (.inl h)), g.execute p (.inr (.inl h))⟩
      shaRead := fun p h => ⟨g.code_canonical (.inr (.inr (.inr (shaText ▸ h)))), g.readableSHA p (shaText ▸ h)⟩
      shaExecute := fun p h => ⟨g.code_canonical (.inr (.inr (.inr (shaText ▸ h)))), g.execute p (.inr (.inr (.inr (shaText ▸ h))))⟩
      inputRead := fun p h => ⟨g.canonicalBuffers p (.inl (.inr (.inl (srcRegion ▸ h)))), g.readablePrk p (srcRegion ▸ h)⟩
      outputWrite := fun p h => ⟨localCall.stack_canonical (dstIn p h).1, g.writableStack p (dstIn p h).1 (dstIn p h).2⟩
      stackRead := fun p h => ⟨localCall.stack_canonical (keyIn p h).1, g.readableStack p (keyIn p h).1⟩
      stackWrite := fun p h => ⟨localCall.stack_canonical (keyIn p h).1, g.writableStack p (keyIn p h).1 (keyIn p h).2⟩
      returnRead := fun p h => ⟨localCall.stack_canonical (linkIn p h).1, g.readableStack p (linkIn p h).1⟩
      returnCanonical := ?_ }
    · rw [src]
      apply g.data.prkBytes.preserved g.data.prkLayout g.data.prkFits g.valid.prk
      intro p h
      exact congrArg (fun v => some (none, v)) (outside p (fun q => g.valid.stackInput.1 p ⟨q,h⟩))
    · rw [dst]
      have aligned := localCall.local_aligned
      omega
    · rw [← keyStack, dstRegion]
      exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ g.valid.stack (by dsimp [depth]; omega)
        (by rw [localCall.stack_bytes]; dsimp [depth]; omega)
    · rw [linkRegion, dstRegion]
      exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ g.valid.stack (by dsimp [depth]; omega)
        (by rw [localCall.stack_bytes]; dsimp [depth]; omega)
    · intro i hi
      have h := caller_region_contains_offset _ g.keyValid i hi
      exact (outside _ (fun p => g.workspace_no_code p (.inr (.inl h)))).trans (g.keyLoaded i hi)
    · rw [expand_profile_key_sha]
      have b : (expandProfileSHAText fast os base).base = expandProfileSHA fast os base := by cases fast <;> rfl
      have same (i : Nat) (hi : i < (expandProfileSHAText fast os base).bytes) :
          called.mem.read (expandProfileSHA fast os base + BitVec.ofNat 64 i) =
            s.mem.read (expandProfileSHA fast os base + BitVec.ofNat 64 i) :=
        outside _ (fun p => g.workspace_no_code p (.inr (.inr (.inr
          (by simpa only [b] using caller_region_contains_offset _ g.shaValid i hi)))))
      cases fast
      · exact fun i hi => (same i hi).trans (g.shaLoaded i hi)
      · exact fun i hi => (same i hi).trans (g.shaLoaded i hi)
    · rw [link]
      exact g.code_canonical (.inl (caller_region_contains_offset (expandImage base) g.expandValid 0x6e (show 0x6e < expand.image.size by decide +kernel)))
  · refine ⟨?_, ?_⟩
    · intro p h
      rcases h with ((input | keyText | sha | ret) | work | out)
      · exact .inl (.inl (.inr (.inl (srcRegion ▸ input))))
      · exact .inl (.inl (.inl (.inr (.inl keyText))))
      · exact .inl (.inl (.inl (.inr (.inr (.inr (shaText ▸ sha))))))
      · exact .inr (.inr (.inr (linkIn p ret)))
      · exact .inr (.inr (.inr (keyIn p work)))
      · exact .inr (.inr (.inr (dstIn p out)))
    · intro p h
      exact .inr (.inr (h.elim (keyIn p) (dstIn p)))

end Crypto.HKDFSHA256.X86_64
