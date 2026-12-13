import Proofs.Ed25519Verify.X86DecodeAdmission
import Proofs.Ed25519Verify.X86Dispatch
import Proofs.Ed25519Sign.X86Digest

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint
  stackRegion_slice stackRegion_valid frame_base_end)
open Crypto.Ed25519.Sign.X86_64 (LinkProfile Replay)
open Crypto.Ed25519.Sign.X86_64.Digest (Message rootImage)
open Crypto.Ed25519.Sign.X86_64.Encode (CodeResources)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedImage)
open Crypto.SHA512 (X86IV)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.Hash.X86_64 (NativeCall localGrants openingFrame prefixRegion countRegion
  outputRegion callerLink shaRegion updateBase finalBase shaBaseOffset)

def hashBase (base : Val) := Stage.hash.address base
def hashShaBase (profile : LinkProfile) (base : Val) := hashBase base + shaBaseOffset profile

def hashShaText (profile : LinkProfile) (base : Val) : Region :=
  ⟨hashShaBase profile base, 2624⟩

def hashCountRegion (base : Val) : Region := ⟨base + 0x348#64, 8⟩

structure HashText (profile : LinkProfile) (base : Val) (scope : BorrowScope)
    (physical : Authority) (s : Cpu) : Prop where
  wrapper : CodeResources scope physical s (hashBase base) (rootImage profile)
  shaValid : (hashShaText profile base).Valid
  shaOwned : ∀ p, (hashShaText profile base).Contains p → scope.shared p
  shaExec : ∀ p, (hashShaText profile base).Contains p → physical.executable p
  shaRead : ∀ p, (hashShaText profile base).Contains p → physical.readable p
  sha : LinkedImage (hashShaBase profile base) s
  iv : ∀ i : Fin 64, s.mem.read (hashShaBase profile base + 2560#64 + BitVec.ofNat 64 i.val) =
    X86IV[i.val]!.toBitVec
  countValid : (hashCountRegion base).Valid
  countOwned : ∀ p, (hashCountRegion base).Contains p → scope.shared p
  countRead : ∀ p, (hashCountRegion base).Contains p → physical.readable p
  countWord : s.mem.readSize .q (hashCountRegion base).base = 64#64

set_option maxRecDepth 12000 in
theorem hashRegions {base root s t} (stage : EnteredStage .hash base s t)
    (outerSP : s.regs.get .rsp = root.regs.get .rsp - 664#64) :
    openingFrame t = regionSlice (frame root) 64 1104 ∧
    callerLink t = regionSlice (frame root) 1168 8 ∧
    prefixRegion t 8 = regionSlice (frame root) 1656 64 ∧
    countRegion t = hashCountRegion base ∧
    outputRegion t = regionSlice (frame root) 1560 64 := by
  have spEq : t.regs.get .rsp = root.regs.get .rsp - 672#64 := by
    rw [stage.sp, outerSP, BitVec.sub_sub]
    rfl
  have prefixReg : t.regs.get .rdi = s.regs.get .rsp + 480#64 := congrArg Prod.fst stage.args
  have countReg : t.regs.get .rsi = base + 0x348#64 := congrArg (fun a => a.2.1) stage.args
  have outReg : t.regs.get .rcx = s.regs.get .rsp + 384#64 := congrArg (fun a => a.2.2.2) stage.args
  have slice (off len : Nat) (within : off ≤ 1840) :
      regionSlice (frame root) off len = ⟨root.regs.get .rsp - BitVec.ofNat 64 (1840 - off), len⟩ :=
    stackRegion_slice _ _ _ _ within
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [openingFrame, Crypto.HMACSHA256.stackRegion, spEq, slice 64 1104 (by decide), BitVec.sub_sub]
    rfl
  · rw [callerLink, spEq, slice 1168 8 (by decide)]
  · rw [prefixRegion, prefixReg, outerSP, slice 1656 64 (by decide)]
    congr 1
    change root.regs.get .rsp - 664#64 + 480#64 = root.regs.get .rsp - 184#64
    bv_omega
  · rw [countRegion, countReg, hashCountRegion]
  · rw [outputRegion, outReg, outerSP, slice 1560 64 (by decide)]
    congr 1
    change root.regs.get .rsp - 664#64 + 384#64 = root.regs.get .rsp - 280#64
    bv_omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def hashCall {profile base scope root s t physical}
    (fr : FrameInput scope root physical)
    (stage : EnteredStage .hash base s t)
    (outerSP : s.regs.get .rsp = root.regs.get .rsp - 664#64)
    (returnCanon : canonical (Stage.hash.continuation base) = true)
    (text : HashText profile base scope physical t)
    (m : ByteList) (extent : Nat)
    (msg : Message scope physical t (s.regs.get .rbp) m extent)
    (pref : ByteArray) (prefSize : pref.size = 8 * 8)
    (prefBytes : ∀ i : Fin pref.size, t.mem.read
      (t.regs.get .rdi + BitVec.ofNat 64 i.val) = pref[i.val]!.toBitVec)
    (total : pref.size + m.bytes.size < 2^64) : NativeCall profile (hashBase base) := by
  let hbase := hashBase base
  let rights := localGrants profile hbase t 8 extent physical
  have frameValid : (frame root).Valid := stackRegion_valid _ _ fr.space
  have spEq : t.regs.get .rsp = root.regs.get .rsp - 672#64 := by
    rw [stage.sp, outerSP, BitVec.sub_sub]
    rfl
  have stackNat : (t.regs.get .rsp).toNat + 672 = (root.regs.get .rsp).toNat := by
    rw [spEq]
    exact frame_base_end _ _ (by have := fr.space; omega)
  have countReg : t.regs.get .rsi = base + 0x348#64 := congrArg (fun a => a.2.1) stage.args
  have msgAddr : t.regs.get .rdx = s.regs.get .rbp := congrArg (fun a => a.2.2.1) stage.args
  have geom := hashRegions stage outerSP
  have stack := geom.1
  have ret := geom.2.1
  have prefR := geom.2.2.1
  have count := geom.2.2.2.1
  have out := geom.2.2.2.2
  have prefFits : 1656 + 64 ≤ (frame root).bytes := by change _ ≤ 1840; decide
  have outFits : 1560 + 64 ≤ (frame root).bytes := by change _ ≤ 1840; decide
  have stackIn (p : Val) (h : (openingFrame t).Contains p) :=
    regionSlice_inside _ 64 1104 frameValid (by change _ ≤ 1840; decide) p (stack ▸ h)
  have retIn (p : Val) (h : (callerLink t).Contains p) :=
    regionSlice_inside _ 1168 8 frameValid (by change _ ≤ 1840; decide) p (ret ▸ h)
  have prefIn (p : Val) (h : (prefixRegion t 8).Contains p) :=
    regionSlice_inside _ 1656 64 frameValid prefFits p (prefR ▸ h)
  have outIn (p : Val) (h : (outputRegion t).Contains p) :=
    regionSlice_inside _ 1560 64 frameValid outFits p (out ▸ h)
  have shaEq : shaRegion profile hbase = hashShaText profile base := rfl
  have away {r : Region} (owned : ∀ p, r.Contains p → scope.shared p) :
      (frame root).Disjoint r :=
    fun p h => fr.separate p (owned p h.2) (fr.own p h.1)
  have msgOwned (p : Val) (h : (⟨t.regs.get .rdx, extent⟩ : Region).Contains p) :=
    msg.owned p (msgAddr ▸ h)
  have shaOwned (p : Val) (h : (shaRegion profile hbase).Contains p) := text.shaOwned p (shaEq ▸ h)
  have countOwned (p : Val) (h : (countRegion t).Contains p) := text.countOwned p (count ▸ h)
  have shaRead (p : Val) (h : (shaRegion profile hbase).Contains p) :
      canonical p = true ∧ rights.readable p :=
    ⟨fr.canonical p (.inl (shaOwned p h)), text.shaRead p (shaEq ▸ h),
      .inl (.inr (.inr (.inr (.inr (.inr h)))))⟩
  have shaExec (p : Val) (h : (shaRegion profile hbase).Contains p) : rights.executable p :=
    ⟨text.shaExec p (shaEq ▸ h), .inr h⟩
  have shaRange (i n : Nat) (fit : i + n ≤ 2624) (p : Val)
      (h : (regionSlice (shaRegion profile hbase) i n).Contains p) :
      (shaRegion profile hbase).Contains p :=
    regionSlice_inside _ _ _ (shaEq.symm ▸ text.shaValid) fit p h
  have shaAt (i : Nat) (fit : i < 2624) :
      (shaRegion profile hbase).Contains (hashShaBase profile base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ (shaEq.symm ▸ text.shaValid) _ fit
  have stackRead (p : Val) (h : (openingFrame t).Contains p) : canonical p = true ∧ rights.readable p :=
    ⟨fr.canonical p (.inr (fr.own p (stackIn p h))), fr.read p (stackIn p h), .inr (.inl h)⟩
  have wraps : CodeAuthority (rootImage profile) hbase rights := by
    refine ⟨?_, ?_⟩
    · intro i within
      have located := caller_region_contains_offset _ text.wrapper.valid i within
      have canon := fr.canonical _ (.inl (text.wrapper.owned _ located))
      exact ⟨canon, text.wrapper.exec _ located, .inl located⟩
    · intro p here write
      rcases here.2 with a | a <;> rcases write.2 with b | b
      · exact away text.wrapper.owned p ⟨stackIn p b, a⟩
      · exact away text.wrapper.owned p ⟨outIn p b, a⟩
      · exact away shaOwned p ⟨stackIn p b, a⟩
      · exact away shaOwned p ⟨outIn p b, a⟩
  refine {
    cpu := t
    physical := physical
    words := 8
    prefixBytes := pref
    message := m
    extent := extent
    stream := ?_
    msg := ?_
    final := ?_
    close := ?_
    prefixLength := prefSize
    prefixData := ?_
    total := total
    outputPrefix := ?_
    outputLength := fun p h => away countOwned p ⟨outIn p h.1, h.2⟩
    outputMessage := fun p h => away msgOwned p ⟨outIn p h.1, h.2⟩ }
  · refine {
      wordsFit := Or.inr rfl
      stackSpace := by have h := fr.space; omega
      start := stage.address
      live := stage.live
      text := text.wrapper.bytes
      code := wraps
      stackWrite := fun p h => ⟨(stackRead p h).1, fr.write p (stackIn p h), .inl h⟩
      prefixRead := fun p h => ⟨fr.canonical p (.inr (fr.own p (prefIn p h))),
        fr.read p (prefIn p h), .inl (.inl h)⟩
      countRead := fun p h => ⟨fr.canonical p (.inl (countOwned p h)),
        text.countRead p (count ▸ h), .inl (.inr (.inl h))⟩
      prefixValid := prefR.symm ▸ regionSlice_valid _ _ _ frameValid prefFits
      countValid := count.symm ▸ text.countValid
      prefixFrame := ?_
      countFrame := fun p h => away countOwned p ⟨stackIn p h.1, h.2⟩
      count := ?_
      child := fr.canonical _ (.inl (shaOwned _ (shaAt 80 (by decide))))
      initLink := ?_
      stackRead := stackRead
      wrapperValid := text.wrapper.valid
      stackWrapper := fun p h => away text.wrapper.owned p ⟨stackIn p h.1, h.2⟩
      updateImage := ?_
      updateTarget := fr.canonical _ (.inl (shaOwned _ (shaAt 176 (by decide)))) }
    · rw [stack, prefR]
      exact regionSlices_disjoint _ 64 1104 _ _ frameValid (by omega) prefFits
    · rw [show t.regs.get .rsi = _ from countReg]
      exact text.countWord
    · refine {
        imageValid := shaEq.symm ▸ text.shaValid
        stackCode := fun p h => away shaOwned p ⟨stackIn p h.1, h.2⟩
        stackAlign := by have h := fr.aligned; omega
        code := text.sha.initCode
        exec := fun p h => ⟨fr.canonical p (.inl (shaOwned p (shaRange 80 83 (by decide) p h))),
          shaExec p (shaRange 80 83 (by decide) p h)⟩
        readable := fun p h => shaRead p (shaRange 2560 64 (by decide) p h)
        ivBytes := text.iv
        linkRead := ?_ }
      have stackValid : (openingFrame t).Valid := stack.symm ▸
        regionSlice_valid _ 64 1104 frameValid (by change 1168 ≤ 1840; decide)
      exact fun p h => stackRead p (regionSlice_inside _ 768 8 stackValid
        (by change 768 + 8 ≤ 1104; decide) p h)
    · refine {
        imageValid := shaEq.symm ▸ text.shaValid
        readable := shaRead
        updateExec := ?_
        blockExec := ?_
        updateBytes := text.sha.stream
        blockBytes := ?_
        table := ?_ }
      · intro p h
        apply shaExec
        apply shaRange 176 305 (by decide)
        have eq : regionSlice (Crypto.SHA512Update.X86_64.codeRegion (updateBase profile hbase)) 0 305 =
            regionSlice (shaRegion profile hbase) 176 305 := by
          simp only [regionSlice, Crypto.SHA512Update.X86_64.codeRegion, updateBase, shaRegion, BitVec.add_zero]
        exact eq ▸ h
      · intro p h
        apply shaExec
        apply shaRange 784 1135 (by decide)
        have eq : regionSlice (Crypto.SHA512Update.X86_64.codeRegion (updateBase profile hbase)) 608 1135 =
            regionSlice (shaRegion profile hbase) 784 1135 := by
          simp only [regionSlice, Crypto.SHA512Update.X86_64.codeRegion, updateBase, shaRegion, BitVec.add_assoc]
          rfl
        exact eq ▸ h
      · change loaded Crypto.SHA512Block.X86_64.blockImage (hashShaBase profile base + 176#64 + 608#64) t
        rw [BitVec.add_assoc, show 176#64 + 608#64 = 784#64 from rfl]
        exact text.sha.compress
      · intro i
        change t.mem.readSize .q (hashShaBase profile base + 176#64 + 1744#64 + BitVec.ofNat 64 (8 * i.val)) = _
        rw [BitVec.add_assoc (hashShaBase profile base) 176#64 1744#64,
          show 176#64 + 1744#64 = 1920#64 from rfl]
        exact text.sha.constants i
  · refine ⟨msgAddr.symm ▸ msg.valid, fun p h => away msgOwned p ⟨stackIn p h.1, h.2⟩,
      msgAddr.symm ▸ msg.aligned, msg.layout, msg.extentFits, msg.fits, msgAddr.symm ▸ msg.encoded, ?_⟩
    intro p h
    exact ⟨fr.canonical p (.inl (msgOwned p h)), msg.read p (msgAddr ▸ h), .inl (.inr (.inr (.inl h)))⟩
  · refine ⟨out.symm ▸ regionSlice_valid _ _ _ frameValid outFits, ?_,
      fun p h => away shaOwned p ⟨outIn p h.1, h.2⟩, ?_,
      fr.canonical _ (.inl (shaOwned _ (shaAt 496 (by decide)))), text.sha.finish, ?_⟩
    · rw [out, stack]
      exact fun p h => regionSlices_disjoint _ 64 1104 _ _ frameValid (by omega) outFits p ⟨h.2, h.1⟩
    · intro p h
      exact ⟨fr.canonical p (.inr (fr.own p (outIn p h))), fr.write p (outIn p h), .inr h⟩
    · intro j fit
      apply shaExec
      rw [finalBase, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply shaAt
      have dim : byteLength Crypto.SHA512CallerRebindImage.X86_64.final ≤ 288 := by decide +kernel
      omega
  · refine ⟨ret.symm ▸ regionSlice_valid _ _ _ frameValid (by change 1176 ≤ 1840; decide), ?_, ?_,
      ?_, stage.link.symm ▸ returnCanon, fun p h => away text.wrapper.owned p ⟨outIn p h.1, h.2⟩⟩
    · rw [ret, stack]
      exact fun p h => regionSlices_disjoint _ 64 1104 1168 8 frameValid
        (by decide) (by change 1176 ≤ 1840; decide) p ⟨h.2, h.1⟩
    · rw [ret, out]
      exact regionSlices_disjoint _ 1168 8 _ _ frameValid (by omega) outFits
    · intro p h
      exact ⟨fr.canonical p (.inr (fr.own p (retIn p h))), fr.read p (retIn p h),
        .inl (.inr (.inr (.inr (.inl h))))⟩
  · exact prefBytes
  · rw [out, prefR]
    exact regionSlices_disjoint _ 1560 64 1656 64 frameValid (by decide) prefFits


end Crypto.Ed25519.Verify.X86_64
