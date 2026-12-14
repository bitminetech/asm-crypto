import Models.HKDFExpandProfiles
import Proofs.HKDFSHA256.ARM64ExpandProfileFrame
import Proofs.HKDFSHA256.ExpandContract

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.Reference
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside
  regionSlice_valid regionSlices_disjoint frame_base_end stackRegion_aligned)
open Crypto.HMACSHA256.ARM64
open Crypto.HMACSHA256.KeyProfile (System armKey)
open Crypto.HMACSHA256.FinishProfile (armFinish armSHATarget)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def expandProfileKeyBase (base : Addr) : Addr := routineAddress base key

def expandProfileFinishBase (base : Addr) : Addr := routineAddress base finish

def expandProfileSHA (fast : Bool) (os : System) (base : Addr) : Addr :=
  relocatedKeyTarget os fast (expandProfileKeyBase base)

def expandProfileCode (fast : Bool) (os : System) (base p : Addr) : Prop :=
  (⟨routineAddress base expand, expand.image.size⟩ : Region).Contains p ∨
    (profileKeyText fast os (expandProfileKeyBase base)).Contains p ∨
    (profileFinishText fast os (expandProfileFinishBase base)).Contains p ∨
    (profileSHAText fast os (expandProfileKeyBase base)).Contains p

theorem expand_profile_shared_sha (fast : Bool) (os : System) (base : Addr) :
    armSHATarget os fast (expandProfileFinishBase base) = expandProfileSHA fast os base := by
  cases os <;> cases fast <;>
    simp only [armSHATarget, expandProfileFinishBase, expandProfileSHA, relocatedKeyTarget,
      expandProfileKeyBase, routineAddress, BitVec.add_assoc] <;> rfl

theorem expand_profile_sha_image (fast : Bool) (os : System) (base : Addr) :
    finishSHAImage fast (armSHATarget os fast (expandProfileFinishBase base)) =
      profileSHAText fast os (expandProfileKeyBase base) := by
  rw [expand_profile_shared_sha]
  cases fast <;> rfl

def expandBorrowScope (fast : Bool) (os : System) (base : Addr) (b : ExpandBuffers) : BorrowScope :=
  b.scope (expandProfileCode fast os base)

def expandProfileBuffers (fast : Bool) (s : Arm64.State) (prkExtent infoExtent scratchCapacity outputCapacity : Nat) :
    ExpandBuffers :=
  ⟨⟨s.readReg64 .x0, prkExtent⟩, ⟨s.readReg64 .x1, infoExtent⟩, s.readReg64 .x2,
    ⟨s.readReg64 .x3, scratchCapacity⟩, ⟨s.readReg64 .x4, outputCapacity⟩, expandProfileFrame fast s⟩

structure ProfileExpandCaller (fast : Bool) (os : System) (base : Addr)
    (s : Arm64.State) (b : ExpandBuffers) (prk info : ByteList) (length : Nat) (authority : Authority) : Prop where
  buffers : b = expandProfileBuffers fast s b.prk.bytes b.info.bytes b.scratch.bytes b.output.bytes
  data : ExpandData b s.mem prk info length
  valid : b.Valid (expandProfileCode fast os base)
  available : expandFrameBytes fast ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  prkAligned : b.prk.base.toNat % 8 = 0
  infoAligned : b.info.base.toNat % 8 = 0
  lengthAligned : b.length.toNat % 8 = 0
  scratchAligned : b.scratch.base.toNat % 8 = 0
  outputAligned : b.output.base.toNat % 8 = 0
  pc : s.pc = routineAddress base expand
  live : s.status = .Running
  loaded : (expandProgram base).CodeLoaded s.mem
  keyValid : (profileKeyText fast os (expandProfileKeyBase base)).Valid
  finishValid : (profileFinishText fast os (expandProfileFinishBase base)).Valid
  shaValid : (profileSHAText fast os (expandProfileKeyBase base)).Valid
  keyLoaded : (programAt (armKey os fast) (expandProfileKeyBase base)).CodeLoaded s.mem
  finishLoaded : (programAt (armFinish os fast) (expandProfileFinishBase base)).CodeLoaded s.mem
  shaLoaded : (finishSHAProgram fast (expandProfileSHA fast os base)).CodeLoaded s.mem
  codeExecute : ∀ p, expandProfileCode fast os base p → authority.executable p
  shaRead : ∀ p, (profileSHAText fast os (expandProfileKeyBase base)).Contains p →
    authority.readable p ∧ s.mem.canRead p 1 = true
  prkRead : ∀ p, b.prk.Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  infoRead : ∀ p, b.info.Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  lengthRead : ∀ p, b.lengthRegion.Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  scratchRead : ∀ p, b.scratch.Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  scratchWrite : ∀ p, b.scratch.Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true
  outputHeaderRead : ∀ p, (regionSlice b.output 0 8).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  outputWrite : ∀ p, b.output.Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true
  stackRead : ∀ p, b.stack.Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  stackWrite : ∀ p, b.stack.Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true

namespace ProfileExpandCaller

variable {fast : Bool} {os : System} {base : Addr} {s : Arm64.State} {b : ExpandBuffers}
  {prk info : ByteList} {length : Nat} {authority : Authority}
  (c : ProfileExpandCaller fast os base s b prk info length authority)
include c

theorem stackEq : b.stack = expandProfileFrame fast s := congrArg ExpandBuffers.stack c.buffers

theorem stackBytes : b.stack.bytes = expandFrameBytes fast := congrArg Region.bytes c.stackEq

theorem localAvailable : expandLower fast ≤ (expandLocalSP s).toNat := by
  have avail := c.available
  unfold expandFrameBytes at avail
  have endFrame := frame_base_end s.sp 192 (by omega)
  change (expandLocalSP s).toNat + 192 = s.sp.toNat at endFrame
  omega

theorem localAligned : (expandLocalSP s).toNat % 16 = 0 :=
  stackRegion_aligned _ _ c.aligned (by decide) (by
    have avail := c.available
    unfold expandFrameBytes at avail
    omega)

theorem stackNotCode {p : Addr} (inStack : b.stack.Contains p) : ¬ expandProfileCode fast os base p :=
  fun code => c.valid.codeReadOnly p code (.inr (.inr inStack))

theorem keyGrant {t : Arm64.State} (stack : t.sp = expandLocalSP s)
    (src : t.readReg64 .x0 = b.prk.base) (dst : t.readReg64 .x1 = (expandProfileKey s).base)
    (pc : t.pc = expandProfileKeyBase base) (running : t.status = .Running)
    (encoded : EncodedByteList t.mem b.prk.base prk)
    (grants : GrantsPreserved s.mem t.mem)
    (keyLoaded : (programAt (armKey os fast) (expandProfileKeyBase base)).CodeLoaded t.mem)
    (shaLoaded : (finishSHAProgram fast (expandProfileSHA fast os base)).CodeLoaded t.mem) :
    ProfileKeyCaller fast os (expandProfileKeyBase base) t prk b.prk.bytes authority := by
  let work := regionSlice b.stack 128 (profileKeyFrameBytes fast)
  let block := regionSlice b.stack (expandLower fast + 96) 64
  have keyStack : profileKeyFrame fast t = work := by
    rw [expand_frame_key_workspace fast s t stack, ← c.stackEq]
  have keyDst : keyOutput t = block := by
    rw [show keyOutput t = ⟨t.readReg64 .x1, 64⟩ from rfl, dst]
    exact (c.stackEq ▸ expand_frame_local_slice fast s 96 64).symm
  have keySrc : keyInput t b.prk.bytes = b.prk := by
    simp only [keyInput, src]
  have sizes := expand_profile_sizes fast
  have space : profileKeyFrameBytes fast ≤ expandLower fast := by cases fast <;> decide
  have finish := c.stackBytes
  unfold expandFrameBytes at finish
  have workFit : 128 + profileKeyFrameBytes fast ≤ expandLower fast + 96 := by omega
  have blockFit : expandLower fast + 96 + 64 ≤ b.stack.bytes := by omega
  have inWork (p : Addr) (h : (profileKeyFrame fast t).Contains p) : b.stack.Contains p :=
    regionSlice_inside _ _ _ c.valid.stack (by omega) p (keyStack ▸ h)
  have inBlock (p : Addr) (h : (keyOutput t).Contains p) : b.stack.Contains p :=
    regionSlice_inside _ _ _ c.valid.stack blockFit p (show block.Contains p from keyDst ▸ h)
  have alignBlock : (keyOutput t).base.toNat % 8 = 0 := by
    change (t.readReg64 .x1).toNat % 8 = 0
    rw [dst]
    change ((expandLocalSP s + 96#64).toNat % 8) = 0
    rw [BitVec.toNat_add]
    have align := c.localAligned
    change (((expandLocalSP s).toNat + 96) % 2 ^ 64) % 8 = 0
    omega
  exact {
    layout := c.data.prkLayout
    fits := c.data.prkFits
    sizeBound := c.data.prkSize
    lengthBound := c.data.prkLength
    encoded := src.symm ▸ encoded
    pc := pc
    live := running
    aligned := stack.symm ▸ c.localAligned
    available := stack.symm ▸ space.trans c.localAvailable
    inputAligned := keySrc.symm ▸ c.prkAligned
    outputAligned := alignBlock
    inputValid := keySrc.symm ▸ c.valid.prk
    outputValid := keyDst.symm ▸ regionSlice_valid _ _ _ c.valid.stack blockFit
    shaValid := c.shaValid
    keyValid := c.keyValid
    stackInput := fun p h => c.valid.stackInput.1 p ⟨inWork p h.1, keySrc ▸ h.2⟩
    stackOutput := fun p h =>
      regionSlices_disjoint _ _ _ _ _ c.valid.stack workFit blockFit p ⟨show work.Contains p from keyStack ▸ h.1, show block.Contains p from keyDst ▸ h.2⟩
    stackSHA := fun p h => c.stackNotCode (inWork p h.1) (.inr (.inr (.inr h.2)))
    stackKey := fun p h => c.stackNotCode (inWork p h.1) (.inr (.inl h.2))
    outputInput := fun p h => c.valid.stackInput.1 p ⟨inBlock p h.1, keySrc ▸ h.2⟩
    outputSHA := fun p h => c.stackNotCode (inBlock p h.1) (.inr (.inr (.inr h.2)))
    outputKey := fun p h => c.stackNotCode (inBlock p h.1) (.inr (.inl h.2))
    keyLoaded := keyLoaded
    shaLoaded := shaLoaded
    inputRead := fun p h => ⟨(c.prkRead p (keySrc ▸ h)).1, grants.read _ _ (c.prkRead p (keySrc ▸ h)).2⟩
    outputWrite := fun p h => ⟨(c.stackWrite p (inBlock p h)).1, grants.write _ _ ▸ (c.stackWrite p (inBlock p h)).2⟩
    stackRead := fun p h => ⟨(c.stackRead p (inWork p h)).1, grants.read _ _ (c.stackRead p (inWork p h)).2⟩
    stackWrite := fun p h => ⟨(c.stackWrite p (inWork p h)).1, grants.write _ _ ▸ (c.stackWrite p (inWork p h)).2⟩
    shaRead := fun p h => ⟨(c.shaRead p h).1, grants.read _ _ (c.shaRead p h).2⟩
    shaExecute := fun p h => c.codeExecute p (.inr (.inr (.inr h)))
    keyExecute := fun p h => c.codeExecute p (.inr (.inl h)) }

theorem finishGrant {t : Arm64.State} {inner : ByteList} {k0 : HmacKeyBlock}
    (stack : t.sp = expandLocalSP s) (src : t.readReg64 .x0 = b.scratch.base + 8#64)
    (keyArg : t.readReg64 .x1 = (expandProfileKey s).base)
    (digest : t.readReg64 .x2 = (expandProfileDigest s).base)
    (pc : t.pc = expandProfileFinishBase base) (running : t.status = .Running)
    (layout : inner.WellFormed) (fits : inner.size ≤ b.scratch.bytes - 8)
    (count : inner.bytes.size < 2 ^ 61)
    (encoded : EncodedByteList t.mem (b.scratch.base + 8#64) inner)
    (keyAt : ∀ i : Fin 64, t.mem.read8 ((expandProfileKey s).base + BitVec.ofNat 64 i.val) = k0[i.val].toBitVec)
    (grants : GrantsPreserved s.mem t.mem)
    (finishLoaded : (programAt (armFinish os fast) (expandProfileFinishBase base)).CodeLoaded t.mem)
    (shaLoaded : (finishSHAProgram fast (expandProfileSHA fast os base)).CodeLoaded t.mem) :
    ProfileFinishCaller fast os (expandProfileFinishBase base) t inner k0 (b.scratch.bytes - 8) authority := by
  let work := regionSlice b.stack 0 (expandLower fast)
  let block := regionSlice b.stack (expandLower fast + 96) 64
  let mac := regionSlice b.stack (expandLower fast + 160) 32
  let input := regionSlice b.scratch 8 (b.scratch.bytes - 8)
  have available := c.localAvailable
  have lower := c.stackBytes
  unfold expandFrameBytes at lower
  have scratchMin := c.data.scratchMin
  have workFit : 0 + expandLower fast ≤ b.stack.bytes := by omega
  have blockFit : expandLower fast + 96 + 64 ≤ b.stack.bytes := by omega
  have macFit : expandLower fast + 160 + 32 ≤ b.stack.bytes := by omega
  have inputFit : 8 + (b.scratch.bytes - 8) ≤ b.scratch.bytes := by omega
  have stackEq : profileFinishWorkspace fast t = work := by
    change Crypto.HMACSHA256.stackRegion t.sp (expandLower fast) = _
    rw [expand_frame_finish_workspace fast s t stack, ← c.stackEq]
  have keyEq : finishKey t = block := by
    rw [show finishKey t = ⟨t.readReg64 .x1, 64⟩ from rfl, keyArg]
    rw [show block = regionSlice b.stack (expandLower fast + 96) 64 from rfl, c.stackEq]
    exact (expand_frame_local_slice fast s 96 64).symm
  have macEq : finishMac t = mac := by
    rw [show finishMac t = ⟨t.readReg64 .x2, 32⟩ from rfl, digest]
    rw [show mac = regionSlice b.stack (expandLower fast + 160) 32 from rfl, c.stackEq]
    exact (expand_frame_local_slice fast s 160 32).symm
  have inputEq : finishInput t (b.scratch.bytes - 8) = input := by
    simp only [finishInput, src, input, regionSlice]
  have inWork (p : Addr) (h : (profileFinishWorkspace fast t).Contains p) : b.stack.Contains p :=
    regionSlice_inside _ _ _ c.valid.stack workFit p (show work.Contains p from stackEq ▸ h)
  have inBlock (p : Addr) (h : (finishKey t).Contains p) : b.stack.Contains p :=
    regionSlice_inside _ _ _ c.valid.stack blockFit p (show block.Contains p from keyEq ▸ h)
  have inMac (p : Addr) (h : (finishMac t).Contains p) : b.stack.Contains p :=
    regionSlice_inside _ _ _ c.valid.stack macFit p (show mac.Contains p from macEq ▸ h)
  have inInput (p : Addr) (h : (finishInput t (b.scratch.bytes - 8)).Contains p) : b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch inputFit p (show input.Contains p from inputEq ▸ h)
  have offsetAligned (off : Nat) (multiple : off % 8 = 0) :
      (expandLocalSP s + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have a := c.localAligned
    omega
  exact {
    layout := layout
    accessible := fits
    sizeBound := by have bound := c.data.scratchSize; omega
    lengthBound := count
    typed := src.symm ▸ encoded
    keyAt := by simpa only [keyArg] using keyAt
    pc := pc
    live := running
    loaded := finishLoaded
    shaLoaded := by rw [expand_profile_shared_sha]; exact shaLoaded
    available := stack.symm ▸ available
    aligned := stack.symm ▸ c.localAligned
    inputAligned := by rw [src, BitVec.toNat_add]; have a := c.scratchAligned; change ((b.scratch.base.toNat + 8) % 2 ^ 64) % 8 = 0; omega
    keyAligned := by rw [keyArg]; exact offsetAligned 96 (by decide)
    outputAligned := by rw [digest]; exact offsetAligned 160 (by decide)
    inputValid := inputEq.symm ▸ regionSlice_valid _ _ _ c.valid.scratch inputFit
    keyValid := keyEq.symm ▸ regionSlice_valid _ _ _ c.valid.stack blockFit
    macValid := macEq.symm ▸ regionSlice_valid _ _ _ c.valid.stack macFit
    imageValid := by rw [expand_profile_sha_image]; exact c.shaValid
    helperValid := c.finishValid
    stackInput := fun p h => c.valid.stackScratch p ⟨inWork p h.1, inInput p h.2⟩
    stackKey := by rw [stackEq, keyEq]; exact regionSlices_disjoint _ _ _ _ _ c.valid.stack (by omega) blockFit
    stackMac := by rw [stackEq, macEq]; exact regionSlices_disjoint _ _ _ _ _ c.valid.stack (by omega) macFit
    stackImage := fun p h => c.stackNotCode (inWork p h.1) (.inr (.inr (.inr (expand_profile_sha_image fast os base ▸ h.2))))
    stackHelper := fun p h => c.stackNotCode (inWork p h.1) (.inr (.inr (.inl h.2)))
    macInput := fun p h => c.valid.stackScratch p ⟨inMac p h.1, inInput p h.2⟩
    macKey := by
      rw [macEq, keyEq]
      intro p h
      exact regionSlices_disjoint _ (expandLower fast + 96) 64 _ _ c.valid.stack (by omega) macFit p h.symm
    macImage := fun p h => c.stackNotCode (inMac p h.1) (.inr (.inr (.inr (expand_profile_sha_image fast os base ▸ h.2))))
    macHelper := fun p h => c.stackNotCode (inMac p h.1) (.inr (.inr (.inl h.2)))
    inputRead := fun p h => ⟨(c.scratchRead p (inInput p h)).1, grants.read _ _ (c.scratchRead p (inInput p h)).2⟩
    keyRead := fun p h => ⟨(c.stackRead p (inBlock p h)).1, grants.read _ _ (c.stackRead p (inBlock p h)).2⟩
    macWrite := fun p h => ⟨(c.stackWrite p (inMac p h)).1, grants.write _ _ ▸ (c.stackWrite p (inMac p h)).2⟩
    stackRead := fun p h => ⟨(c.stackRead p (inWork p h)).1, grants.read _ _ (c.stackRead p (inWork p h)).2⟩
    stackWrite := fun p h => ⟨(c.stackWrite p (inWork p h)).1, grants.write _ _ ▸ (c.stackWrite p (inWork p h)).2⟩
    shaRead := fun p h => by
      have r := c.shaRead p (expand_profile_sha_image fast os base ▸ h)
      exact ⟨r.1, grants.read _ _ r.2⟩
    helperExecute := fun p h => c.codeExecute p (.inr (.inr (.inl h)))
    shaExecute := fun p h => c.codeExecute p (.inr (.inr (.inr (expand_profile_sha_image fast os base ▸ h)))) }

theorem keyScope {t : Arm64.State} (stack : t.sp = expandLocalSP s)
    (src : t.readReg64 .x0 = b.prk.base) (dst : t.readReg64 .x1 = (expandProfileKey s).base) :
    NestedScope (profileKeyScope fast os (expandProfileKeyBase base) t b.prk.bytes)
      (expandBorrowScope fast os base b) := by
  let work := regionSlice b.stack 128 (profileKeyFrameBytes fast)
  let block := regionSlice b.stack (expandLower fast + 96) 64
  have workEq : profileKeyFrame fast t = work := by
    rw [expand_frame_key_workspace fast s t stack, ← c.stackEq]
  have keyEq : keyOutput t = block := by
    rw [show keyOutput t = ⟨t.readReg64 .x1, 64⟩ from rfl, dst]
    change expandProfileKey s = regionSlice b.stack (expandLower fast + 96) 64
    rw [c.stackEq]
    exact (expand_frame_local_slice fast s 96 64).symm
  have srcEq : keyInput t b.prk.bytes = b.prk := by simp only [keyInput, src]
  have size := c.stackBytes
  have relation := (expand_profile_sizes fast).2
  have space : profileKeyFrameBytes fast ≤ expandLower fast := by cases fast <;> decide
  unfold expandFrameBytes at size
  have writable (p : Addr) (h : (profileKeyScope fast os (expandProfileKeyBase base) t b.prk.bytes).exclusive p) :
      (expandBorrowScope fast os base b).exclusive p := by
    rcases h with out | reserve
    · exact .inr (.inr (regionSlice_inside _ _ _ c.valid.stack (by omega) p
        (show block.Contains p from keyEq ▸ out)))
    · exact .inr (.inr (regionSlice_inside _ _ _ c.valid.stack (by omega) p
        (show work.Contains p from workEq ▸ reserve)))
  refine ⟨?_, writable⟩
  intro p h
  rcases h with (input | keyImage | shaImage) | writes
  · exact .inl (.inr (.inl (srcEq ▸ input)))
  · exact .inl (.inl (.inr (.inl keyImage)))
  · exact .inl (.inl (.inr (.inr (.inr shaImage))))
  · exact .inr (writable p writes)

theorem finishScope {t : Arm64.State} (stack : t.sp = expandLocalSP s)
    (src : t.readReg64 .x0 = b.scratch.base + 8#64) (keyArg : t.readReg64 .x1 = (expandProfileKey s).base)
    (macArg : t.readReg64 .x2 = (expandProfileDigest s).base) :
    NestedScope (profileFinishScope fast os (expandProfileFinishBase base) t (b.scratch.bytes - 8))
      (expandBorrowScope fast os base b) := by
  let work := regionSlice b.stack 0 (expandLower fast)
  let block := regionSlice b.stack (expandLower fast + 96) 64
  let mac := regionSlice b.stack (expandLower fast + 160) 32
  let input := regionSlice b.scratch 8 (b.scratch.bytes - 8)
  have workEq : profileFinishWorkspace fast t = work := by
    change Crypto.HMACSHA256.stackRegion t.sp (expandLower fast) = _
    rw [expand_frame_finish_workspace fast s t stack, ← c.stackEq]
  have keyEq : finishKey t = block := by
    rw [show finishKey t = ⟨t.readReg64 .x1, 64⟩ from rfl, keyArg]
    change expandProfileKey s = regionSlice b.stack (expandLower fast + 96) 64
    rw [c.stackEq]
    exact (expand_frame_local_slice fast s 96 64).symm
  have macEq : finishMac t = mac := by
    rw [show finishMac t = ⟨t.readReg64 .x2, 32⟩ from rfl, macArg]
    change expandProfileDigest s = regionSlice b.stack (expandLower fast + 160) 32
    rw [c.stackEq]
    exact (expand_frame_local_slice fast s 160 32).symm
  have inputEq : finishInput t (b.scratch.bytes - 8) = input := by simp only [finishInput, src, input, regionSlice]
  have size := c.stackBytes
  have scratchMin := c.data.scratchMin
  unfold expandFrameBytes at size
  have writable (p : Addr) (h : (profileFinishScope fast os (expandProfileFinishBase base) t
      (b.scratch.bytes - 8)).exclusive p) : (expandBorrowScope fast os base b).exclusive p := by
    rcases h with stackHit | macHit
    · exact .inr (.inr (regionSlice_inside _ _ _ c.valid.stack (by omega) p
        (show work.Contains p from workEq ▸ stackHit)))
    · exact .inr (.inr (regionSlice_inside _ _ _ c.valid.stack (by omega) p
        (show mac.Contains p from macEq ▸ macHit)))
  refine ⟨?_, writable⟩
  intro p h
  rcases h with (message | blockHit | helper | shaText) | writes
  · exact .inr (.inl (regionSlice_inside _ _ _ c.valid.scratch (by omega) p
      (show input.Contains p from inputEq ▸ message)))
  · exact .inr (.inr (.inr (regionSlice_inside _ _ _ c.valid.stack (by omega) p
      (show block.Contains p from keyEq ▸ blockHit))))
  · exact .inl (.inl (.inr (.inr (.inl helper))))
  · exact .inl (.inl (.inr (.inr (.inr (expand_profile_sha_image fast os base ▸ shaText)))))
  · exact .inr (writable p writes)

end ProfileExpandCaller
end Crypto.HKDFSHA256.ARM64
