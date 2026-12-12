import Proofs.Ed25519Sign.X86EncodeAdmission
import Proofs.Ed25519Sign.X86HashReplay
import Proofs.Ed25519Hash.X86Scheduling

namespace Crypto.Ed25519.Sign.X86_64.Digest

open X86 Crypto.Baseline
open Crypto.Ed25519.Hash.X86_64 (NativeCall MessageMemory OpeningMemory InitLinkMemory FinalMemory
  ReturnMemory UpdateCode StreamingMemory localGrants hashScope openingFrame prefixRegion countRegion
  outputRegion callerLink wrapperRegion shaRegion initBase updateBase finalBase)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint stackRegion_slice frame_base_end EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64.Encode (CodeResources)
open Crypto.Ed25519.Sign.X86_64.Multiply (slice_members slice_shared_disjoint)
open Crypto.Reference (ByteList)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)

inductive Slot | nonce | challenge

def Slot.stage : Slot → Stage
  | .nonce => .nonceHash
  | .challenge => .challengeHash

def Slot.prefix : Slot → Nat
  | .nonce => 32
  | .challenge => 64

def Slot.words : Slot → Nat
  | .nonce => 4
  | .challenge => 8

def Slot.count : Slot → Nat
  | .nonce => 1200
  | .challenge => 1208

def Slot.dest : Slot → Nat
  | .nonce => 128
  | .challenge => 192

theorem Slot.prefixSize (slot : Slot) : slot.prefix = 8 * slot.words := by
  cases slot <;> decide

abbrev address (base : Val) := childBase base .nonceHash

def countAddress (slot : Slot) (base : Val) := base + BitVec.ofNat 64 slot.count

def lengthRegion (slot : Slot) (base : Val) : Region := ⟨countAddress slot base, 8⟩

theorem dispatch_shape (slot : Slot) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let out := childEntry slot.stage s
    out.rip = address base ∧ out.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ out.ms = none ∧
      out.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 slot.prefix ∧
      out.regs.get .rsi = countAddress slot base ∧ out.regs.get .rdx = s.regs.get .rbx ∧
      out.regs.get .rcx = s.regs.get .rsp + BitVec.ofNat 64 slot.dest := by
  have location : childBase base slot.stage = address base := by cases slot <;> rfl
  have machine := child_dispatch_model slot.stage base s pc live (location.symm ▸ target)
  have args := dispatch_child slot.stage base s pc live
  have awake := setup_live slot.stage s live
  dsimp only
  rw [machine]
  simp only [location, awake, Regs.get_set_same, true_and,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rsi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdx),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rcx)]
  cases slot <;>
    simp only [Slot.stage, Slot.prefix, Slot.dest, Slot.count, countAddress, arguments] at args ⊢ <;>
    exact ⟨congrArg Prod.fst args, congrArg (fun a => a.2.1) args,
      congrArg (fun a => a.2.2.1) args, congrArg (fun a => a.2.2.2) args⟩

theorem regions (slot : Slot) (base : Val) (initial s : Cpu)
    (parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let out := childEntry slot.stage s
    openingFrame out = regionSlice (frame initial) 64 1104 ∧
      callerLink out = regionSlice (frame initial) 1168 8 ∧
      prefixRegion out slot.words = regionSlice (frame initial) (1176 + slot.prefix) slot.prefix ∧
      countRegion out = lengthRegion slot base ∧
      outputRegion out = regionSlice (frame initial) (1176 + slot.dest) 64 := by
  obtain ⟨_, stack, _, pref, count, _, dest⟩ := dispatch_shape slot base s pc live target
  let sp := initial.regs.get .rsp
  have slice (off len : Nat) (within : off ≤ 1712) :
      regionSlice (frame initial) off len = ⟨sp - BitVec.ofNat 64 (1712 - off), len⟩ :=
    stackRegion_slice sp 1712 off len within
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [openingFrame, Crypto.HMACSHA256.stackRegion, stack, parentStack, slice 64 1104 (by decide), BitVec.sub_sub]
    rfl
  · rw [callerLink, stack, parentStack, slice 1168 8 (by decide), BitVec.sub_sub]
    rfl
  · rw [prefixRegion, pref, ← slot.prefixSize]
    cases slot
    · rw [show Slot.prefix .nonce = 32 from rfl, slice 1208 32 (by decide), parentStack]
      congr 1
      change sp - 536#64 + 32#64 = sp - 504#64
      bv_omega
    · rw [show Slot.prefix .challenge = 64 from rfl, slice 1240 64 (by decide), parentStack]
      congr 1
      change sp - 536#64 + 64#64 = sp - 472#64
      bv_omega
  · rw [countRegion, count, lengthRegion]
  · rw [outputRegion, dest, parentStack]
    cases slot
    · rw [show 1176 + Slot.dest .nonce = 1304 from rfl, slice 1304 64 (by decide)]
      congr 1
      change sp - 536#64 + 128#64 = sp - 408#64
      bv_omega
    · rw [show 1176 + Slot.dest .challenge = 1368 from rfl, slice 1368 64 (by decide)]
      congr 1
      change sp - 536#64 + 192#64 = sp - 344#64
      bv_omega

open Crypto.Keccak256 (byteLength)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedImage)
open Crypto.SHA512 (X86IV)
open Crypto.Poly1305.X86_64 (CodeAuthority)

def rootImage (profile : LinkProfile) := (Crypto.Ed25519.Hash.X86_64.image profile).toList

structure Text (profile : LinkProfile) (base : Val) (scope : BorrowScope) (physical : Authority) (s : Cpu) : Prop where
  wrapper : CodeResources scope physical s (address base) (rootImage profile)
  shaValid : (shaText profile base).Valid
  shaOwned : ∀ p, (shaText profile base).Contains p → scope.shared p
  shaExec : ∀ p, (shaText profile base).Contains p → physical.executable p
  shaRead : ∀ p, (shaText profile base).Contains p → physical.readable p
  sha : LinkedImage (shaBase profile base) s
  iv : ∀ i : Fin 64, s.mem.read (shaBase profile base + 2560#64 + BitVec.ofNat 64 i.val) = X86IV[i.val]!.toBitVec
  countValid : ∀ slot, (lengthRegion slot base).Valid
  countOwned : ∀ slot p, (lengthRegion slot base).Contains p → scope.shared p
  countRead : ∀ slot p, (lengthRegion slot base).Contains p → physical.readable p
  countWords : ∀ slot, s.mem.readSize .q (countAddress slot base) = BitVec.ofNat 64 (8 * slot.words)

structure Message (scope : BorrowScope) (physical : Authority) (s : Cpu) (descriptor : Val)
    (message : ByteList) (extent : Nat) : Prop where
  valid : (⟨descriptor, extent⟩ : Region).Valid
  aligned : descriptor.toNat % 8 = 0
  layout : message.WellFormed
  extentFits : extent < 2^64
  fits : message.size ≤ extent
  encoded : EncodedByteList (byteView s.mem) descriptor message
  owned : ∀ p, (⟨descriptor, extent⟩ : Region).Contains p → scope.shared p
  read : ∀ p, (⟨descriptor, extent⟩ : Region).Contains p → physical.readable p

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def childCall {profile base scope initial} (c : EntryInput profile base scope initial)
    (slot : Slot) (s : Cpu) (parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true)
    (returnWord : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
      base + BitVec.ofNat 64 (stageSite slot.stage + 5))
    (text : Text profile base scope c.physical (childEntry slot.stage s))
    (m : ByteList) (extent : Nat)
    (msg : Message scope c.physical (childEntry slot.stage s) (s.regs.get .rbx) m extent)
    (pref : ByteArray) (prefSize : pref.size = 8 * slot.words)
    (prefBytes : ∀ i : Fin pref.size, (childEntry slot.stage s).mem.read
      (s.regs.get .rsp + BitVec.ofNat 64 slot.prefix + BitVec.ofNat 64 i.val) = pref[i.val]!.toBitVec)
    (total : pref.size + m.bytes.size < 2^64) : NativeCall profile (address base) := by
  let t := childEntry slot.stage s
  let hbase := address base
  let rights := localGrants profile hbase t slot.words extent c.physical
  have shape := dispatch_shape slot base s pc live target
  have geom := regions slot base initial s parentStack pc live target
  have stack : openingFrame t = _ := geom.1
  have ret : callerLink t = _ := geom.2.1
  have prefR : prefixRegion t slot.words = _ := geom.2.2.1
  have count : countRegion t = _ := geom.2.2.2.1
  have out : outputRegion t = _ := geom.2.2.2.2
  have msgAddr : t.regs.get .rdx = s.regs.get .rbx := shape.2.2.2.2.2.1
  have shaEq : shaRegion profile hbase = shaText profile base := rfl
  have spEq : t.regs.get .rsp = initial.regs.get .rsp - 544#64 := by
    rw [show t.regs.get .rsp = _ from shape.2.1, parentStack, BitVec.sub_sub]
    rfl
  have stackNat : (t.regs.get .rsp).toNat + 544 = (initial.regs.get .rsp).toNat := by
    rw [spEq]
    exact frame_base_end _ _ (by have := c.stackSpace; omega)
  have prefFits : 1176 + slot.prefix + slot.prefix ≤ 1712 := by cases slot <;> decide
  have outFits : 1176 + slot.dest + 64 ≤ 1712 := by cases slot <;> decide
  have slotCanonical : canonical (base + BitVec.ofNat 64 (stageSite slot.stage + 5)) = true :=
    c.canonical _ (c.ownsText _ (by cases slot <;> decide +kernel))
  have stackIn (p : Val) (h : (openingFrame t).Contains p) := c.framePart 64 1104 (by decide) p (stack ▸ h)
  have retIn (p : Val) (h : (callerLink t).Contains p) := c.framePart 1168 8 (by decide) p (ret ▸ h)
  have prefIn (p : Val) (h : (prefixRegion t slot.words).Contains p) := c.framePart _ _ prefFits p (prefR ▸ h)
  have outIn (p : Val) (h : (outputRegion t).Contains p) := c.framePart _ 64 outFits p (out ▸ h)
  have away {r : Region} (owned : ∀ p, r.Contains p → scope.shared p) :
      (frame initial).Disjoint r :=
    fun p h => c.sharedStable p (owned p h.2) (c.frameOwned p h.1)
  have msgOwned (p : Val) (h : (⟨t.regs.get .rdx, extent⟩ : Region).Contains p) :=
    msg.owned p (msgAddr ▸ h)
  have shaOwned (p : Val) (h : (shaRegion profile hbase).Contains p) := text.shaOwned p (shaEq ▸ h)
  have countOwned (p : Val) (h : (countRegion t).Contains p) := text.countOwned slot p (count ▸ h)
  have shaRead (p : Val) (h : (shaRegion profile hbase).Contains p) :
      canonical p = true ∧ rights.readable p :=
    ⟨c.canonical p (.inl (shaOwned p h)), text.shaRead p (shaEq ▸ h),
      .inl (.inr (.inr (.inr (.inr (.inr h)))))⟩
  have shaExec (p : Val) (h : (shaRegion profile hbase).Contains p) : rights.executable p :=
    ⟨text.shaExec p (shaEq ▸ h), .inr h⟩
  have shaRange (i n : Nat) (fit : i + n ≤ 2624) (p : Val)
      (h : (regionSlice (shaRegion profile hbase) i n).Contains p) :
      (shaRegion profile hbase).Contains p :=
    regionSlice_inside _ _ _ (shaEq.symm ▸ text.shaValid) fit p h
  have shaAt (i : Nat) (fit : i < 2624) :
      (shaRegion profile hbase).Contains (shaBase profile base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ (shaEq.symm ▸ text.shaValid) _ fit
  have stackRead (p : Val) (h : (openingFrame t).Contains p) : canonical p = true ∧ rights.readable p :=
    ⟨c.canonical p (.inr (c.frameOwned p (stackIn p h))), c.readFrame p (stackIn p h), .inr (.inl h)⟩
  have wraps : CodeAuthority (rootImage profile) hbase rights := by
    refine ⟨?_, ?_⟩
    · intro i within
      have located := caller_region_contains_offset _ text.wrapper.valid i within
      have canon := c.canonical _ (.inl (text.wrapper.owned _ located))
      exact ⟨canon, text.wrapper.exec _ located, .inl located⟩
    · intro p here write
      rcases here.2 with a | a <;> rcases write.2 with b | b
      · exact away text.wrapper.owned p ⟨stackIn p b, a⟩
      · exact away text.wrapper.owned p ⟨outIn p b, a⟩
      · exact away shaOwned p ⟨stackIn p b, a⟩
      · exact away shaOwned p ⟨outIn p b, a⟩
  refine {
    cpu := t
    physical := c.physical
    words := slot.words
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
      wordsFit := by cases slot <;> (first | exact .inl rfl | exact .inr rfl)
      stackSpace := by have := c.stackSpace; omega
      start := shape.1
      live := shape.2.2.1
      text := text.wrapper.bytes
      code := wraps
      stackWrite := fun p h => ⟨(stackRead p h).1, c.writeFrame p (stackIn p h), .inl h⟩
      prefixRead := fun p h => ⟨c.canonical p (.inr (c.frameOwned p (prefIn p h))),
        c.readFrame p (prefIn p h), .inl (.inl h)⟩
      countRead := fun p h => ⟨c.canonical p (.inl (countOwned p h)),
        text.countRead slot p (count ▸ h), .inl (.inr (.inl h))⟩
      prefixValid := prefR.symm ▸ regionSlice_valid _ _ _ c.frameValid prefFits
      countValid := count.symm ▸ text.countValid slot
      prefixFrame := ?_
      countFrame := fun p h => away countOwned p ⟨stackIn p h.1, h.2⟩
      count := ?_
      child := c.canonical _ (.inl (shaOwned _ (shaAt 80 (by decide))))
      initLink := ?_
      stackRead := stackRead
      wrapperValid := text.wrapper.valid
      stackWrapper := fun p h => away text.wrapper.owned p ⟨stackIn p h.1, h.2⟩
      updateImage := ?_
      updateTarget := c.canonical _ (.inl (shaOwned _ (shaAt 176 (by decide)))) }
    · rw [stack, prefR]
      exact regionSlices_disjoint _ 64 1104 _ _ c.frameValid (by omega) prefFits
    · rw [show t.regs.get .rsi = _ from shape.2.2.2.2.1]
      exact text.countWords slot
    · refine {
        imageValid := shaEq.symm ▸ text.shaValid
        stackCode := fun p h => away shaOwned p ⟨stackIn p h.1, h.2⟩
        stackAlign := by have := c.stackAligned; omega
        code := text.sha.initCode
        exec := fun p h => ⟨c.canonical p (.inl (shaOwned p (shaRange 80 83 (by decide) p h))),
          shaExec p (shaRange 80 83 (by decide) p h)⟩
        readable := fun p h => shaRead p (shaRange 2560 64 (by decide) p h)
        ivBytes := text.iv
        linkRead := ?_ }
      have stackValid : (openingFrame t).Valid := stack.symm ▸
        regionSlice_valid _ 64 1104 c.frameValid (by change 1168 ≤ 1712; decide)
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
      · change loaded Crypto.SHA512Block.X86_64.blockImage (shaBase profile base + 176#64 + 608#64) t
        rw [BitVec.add_assoc, show 176#64 + 608#64 = 784#64 from rfl]
        exact text.sha.compress
      · intro i
        change t.mem.readSize .q (shaBase profile base + 176#64 + 1744#64 + BitVec.ofNat 64 (8 * i.val)) = _
        rw [BitVec.add_assoc (shaBase profile base) 176#64 1744#64,
          show 176#64 + 1744#64 = 1920#64 from rfl]
        exact text.sha.constants i
  · refine ⟨msgAddr.symm ▸ msg.valid, fun p h => away msgOwned p ⟨stackIn p h.1, h.2⟩,
      msgAddr.symm ▸ msg.aligned, msg.layout, msg.extentFits, msg.fits, msgAddr.symm ▸ msg.encoded, ?_⟩
    intro p h
    exact ⟨c.canonical p (.inl (msgOwned p h)), msg.read p (msgAddr ▸ h), .inl (.inr (.inr (.inl h)))⟩
  · refine ⟨out.symm ▸ regionSlice_valid _ _ _ c.frameValid outFits, ?_,
      fun p h => away shaOwned p ⟨outIn p h.1, h.2⟩, ?_,
      c.canonical _ (.inl (shaOwned _ (shaAt 496 (by decide)))), text.sha.finish, ?_⟩
    · rw [out, stack]
      exact fun p h => regionSlices_disjoint _ 64 1104 _ _ c.frameValid (by omega) outFits p ⟨h.2, h.1⟩
    · intro p h
      exact ⟨c.canonical p (.inr (c.frameOwned p (outIn p h))), c.writeFrame p (outIn p h), .inr h⟩
    · intro j fit
      apply shaExec
      rw [finalBase, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply shaAt
      have dim : byteLength Crypto.SHA512CallerRebindImage.X86_64.final ≤ 288 := by decide +kernel
      omega
  · refine ⟨ret.symm ▸ regionSlice_valid _ _ _ c.frameValid (by change 1176 ≤ 1712; decide), ?_, ?_,
      ?_, returnWord.symm ▸ slotCanonical, fun p h => away text.wrapper.owned p ⟨outIn p h.1, h.2⟩⟩
    · rw [ret, stack]
      exact fun p h => regionSlices_disjoint _ 64 1104 1168 8 c.frameValid
        (by decide) (by change 1176 ≤ 1712; decide) p ⟨h.2, h.1⟩
    · rw [ret, out]
      exact regionSlices_disjoint _ 1168 8 _ _ c.frameValid (by omega) outFits
    · intro p h
      exact ⟨c.canonical p (.inr (c.frameOwned p (retIn p h))), c.readFrame p (retIn p h),
        .inl (.inr (.inr (.inr (.inl h))))⟩
  · intro i
    rw [show t.regs.get .rdi = _ from shape.2.2.2.1]
    exact prefBytes i
  · rw [out, prefR]
    exact fun p h => regionSlices_disjoint _ _ _ _ _ c.frameValid (by cases slot <;> decide) outFits p ⟨h.2, h.1⟩

end Crypto.Ed25519.Sign.X86_64.Digest
