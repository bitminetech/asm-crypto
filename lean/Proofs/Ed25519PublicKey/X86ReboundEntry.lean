
import Proofs.Ed25519PublicKey.X86ReboundExpandMatched
import Proofs.Ed25519PublicKey.X86CallerHashSeed
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.SHA512Block.X86_64 (seedCall machineSeedCall_replays)
open Crypto.SHA512Blocks.X86_64.Caller (CallerEntry LinkedImage callMemory returnRegion seedDescriptor)
open Crypto.ARM64.Imported (address_delta caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (CallerGeometry)

def parentFrame (root : Cpu) : Region := ⟨root.regs.get .rsp - 1416#64, 1416⟩

private theorem slotBase (p : Val) (depth offset : Nat) (fits : 1416 = depth + offset) :
    p - BitVec.ofNat 64 depth = p - 1416#64 + BitVec.ofNat 64 offset := by
  have point : (1416#64 : Val) = BitVec.ofNat 64 depth + BitVec.ofNat 64 offset := by
    rw [← BitVec.ofNat_add, ← fits]
  rw [point, ← BitVec.sub_sub, BitVec.sub_add_cancel]

structure RootSHAResources (windows : Bool) (base : Val) (auth : Authority) (root : Cpu) : Prop where
  stackValid : (parentFrame root).Valid
  stackAvailable : 1416 ≤ (root.regs.get .rsp).toNat
  stackAligned : (root.regs.get .rsp).toNat % 16 = 8
  imageValid : (⟨imageBase windows base .sha512, 2624⟩ : Region).Valid
  imageStack : (parentFrame root).Disjoint ⟨imageBase windows base .sha512, 2624⟩
  executable : ∀ p, (⟨imageBase windows base .sha512, 2624⟩ : Region).Contains p → auth.executable p
  textRead : ∀ p, (⟨imageBase windows base .sha512, 2624⟩ : Region).Contains p → auth.readable p
  textCanonical : ∀ p, (⟨imageBase windows base .sha512, 2624⟩ : Region).Contains p → canonical p = true
  stackRead : ∀ p, (parentFrame root).Contains p → auth.readable p
  stackWrite : ∀ p, (parentFrame root).Contains p → auth.writable p
  stackCanonical : ∀ p, (parentFrame root).Contains p → canonical p = true
  loaded : LinkedImage (imageBase windows base .sha512) (expandSHAEntry windows (publicExpandEntry root))

private theorem x86StackMod (p : Val) (available : 1416 ≤ p.toNat)
    (aligned : p.toNat % 16 = 8) (depth : Nat) (fits : depth ≤ 1416) :
    (p - BitVec.ofNat 64 depth).toNat % 16 = (8 + 16 - depth % 16) % 16 := by
  have size : depth < 2 ^ 64 := by omega
  have dep : (BitVec.ofNat 64 depth).toNat = depth := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt size]
  have below : BitVec.ofNat 64 depth ≤ p := by rw [BitVec.le_def, dep]; omega
  rw [BitVec.toNat_sub_of_le below, dep]
  omega

private theorem seedWellFormed (seed : Vector UInt8 32) :
    (seedDescriptor seed).WellFormed := by
  constructor <;> simp [seedDescriptor, ByteArray.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem reboundSHACaller {windows base auth root seed}
    (entry : CallerExpandMemory windows base auth root)
    (res : RootSHAResources windows base auth root)
    (ready : ExpandSeedSnapshot (publicExpandEntry root))
    (bytes : ∀ i : Fin 32, let s := publicExpandEntry root
      s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec) :
    CallerEntry (imageBase windows base .sha512) (expandSHAEntry windows (publicExpandEntry root))
      (seedDescriptor seed) 56 auth := by
  let sp := root.regs.get .rsp
  let before := publicExpandEntry root
  let sha := expandSHAEntry windows before
  let baseSHA := imageBase windows base .sha512
  let mem := callMemory baseSHA sha 56
  have expanded := publicKeyExpandEntry_fromMemory entry.top
  have setup := publicKeyExpandPrefix_placement entry
  have data := expandHashEntry_data setup ready
  have seedIn := expandHashEntry_encoded setup ready bytes
  have descriptor : sha.regs.get .rdi = sp - 376#64 := by
    have ptr : sha.regs.get .rdi = before.regs.get .rsp - 120#64 := data.descriptor
    exact ptr.trans ((congrArg (· - 120#64) expanded.stack).trans (BitVec.sub_sub sp 256#64 120#64))
  have output : sha.regs.get .rsi = sp - 248#64 := data.output.trans expanded.scalar
  have stack : sha.regs.get .rsp = sp - 384#64 :=
    data.stack.trans ((congrArg (· - 128#64) expanded.stack).trans (BitVec.sub_sub sp 256#64 128#64))
  have input : mem.input = regionSlice (parentFrame root) 1040 56 :=
    congrArg (fun p : Val => Region.mk p 56) (descriptor.trans (slotBase sp 376 1040 (by decide)))
  have digest : mem.digest = regionSlice (parentFrame root) 1168 64 :=
    congrArg (fun p : Val => Region.mk p 64) (output.trans (slotBase sp 248 1168 (by decide)))
  have frame : mem.frame = regionSlice (parentFrame root) 0 1032 := by
    change (⟨sha.regs.get .rsp - 1032#64, 1032⟩ : Region) = _
    rw [stack, BitVec.sub_sub]
    exact congrArg (fun p : Val => Region.mk p 1032) (slotBase sp 1416 0 (by decide))
  have link : returnRegion sha = regionSlice (parentFrame root) 1032 8 :=
    congrArg (fun p : Val => Region.mk p 8) (stack.trans (slotBase sp 384 1032 (by decide)))
  have image : mem.image = (⟨baseSHA, 2624⟩ : Region) := rfl
  have support (off n : Nat) (fit : off + n ≤ 1416) :
      ∀ p, (regionSlice (parentFrame root) off n).Contains p → (parentFrame root).Contains p :=
    regionSlice_inside _ _ _ res.stackValid fit
  have readable (p : Val) (h : mem.input.Contains p) : auth.readable p := by
    rw [input] at h
    exact res.stackRead p (support 1040 56 (by decide) p h)
  have frameHeld (p : Val) (h : mem.frame.Contains p) : (parentFrame root).Contains p := by
    rw [frame] at h
    exact support 0 1032 (by decide) p h
  have digestHeld (p : Val) (h : mem.digest.Contains p) : (parentFrame root).Contains p := by
    rw [digest] at h
    exact support 1168 64 (by decide) p h
  have linkHeld (p : Val) (h : (returnRegion sha).Contains p) : (parentFrame root).Contains p := by
    rw [link] at h
    exact support 1032 8 (by decide) p h
  have valid : mem.Valid (seedDescriptor seed) auth := by
    refine ⟨seedWellFormed seed, by change 56 < 2 ^ 64; decide, by change 56 ≤ 56; decide, ?_, ?_, ?_, res.imageValid, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, readable, fun p h => res.stackRead p (frameHeld p h),
      res.textRead, fun p h => res.stackWrite p (frameHeld p h),
      fun p h => res.stackWrite p (digestHeld p h)⟩
    · rw [input]; exact regionSlice_valid _ _ _ res.stackValid (by change 1040 + 56 ≤ 1416; decide)
    · rw [digest]; exact regionSlice_valid _ _ _ res.stackValid (by change 1168 + 64 ≤ 1416; decide)
    · rw [frame]; exact regionSlice_valid _ _ _ res.stackValid (by change 0 + 1032 ≤ 1416; decide)
    · change (sha.regs.get .rdi).toNat % 8 = 0
      rw [descriptor]
      have aligned := x86StackMod sp res.stackAvailable res.stackAligned 376 (by decide)
      change (sp - 376#64).toNat % 16 = 0 at aligned
      omega
    · change (sha.regs.get .rsi).toNat % 8 = 0
      rw [output]
      have aligned := x86StackMod sp res.stackAvailable res.stackAligned 248 (by decide)
      change (sp - 248#64).toNat % 16 = 0 at aligned
      omega
    · rw [digest, input]
      exact fun p both => regionSlices_disjoint _ 1040 56 1168 64 res.stackValid (by decide) (by change 1168 + 64 ≤ 1416; decide) p ⟨both.2, both.1⟩
    · rw [digest, frame]
      exact fun p both => regionSlices_disjoint _ 0 1032 1168 64 res.stackValid (by decide) (by change 1168 + 64 ≤ 1416; decide) p ⟨both.2, both.1⟩
    · exact fun p both => res.imageStack p ⟨digestHeld p both.1, both.2⟩
    · rw [frame, input]
      exact regionSlices_disjoint _ 0 1032 1040 56 res.stackValid (by decide) (by change 1040 + 56 ≤ 1416; decide)
    · exact fun p both => res.imageStack p ⟨frameHeld p both.1, both.2⟩
  have call := machineSeedCall_replays expandDecode (expandImage windows) (base + 1040#64) auth _
    84 (hashOffset windows - 89#64) (by decide) (expand_decodes windows).2.2.2.2.1 setup.call
  have initial : sha.rip = baseSHA := by
    have shape : sha.rip = (expandCallSite before).rip + 5#64 + (hashOffset windows - 89#64) := call.pc
    rw [shape, setup.call.site]
    have a (p off : Val) : p + 84#64 + 5#64 + (off - 89#64) = p + off := by
      rw [BitVec.add_assoc p, BitVec.add_assoc p, show 84#64 + 5#64 = 89#64 from rfl,
        BitVec.add_comm 89#64, BitVec.sub_add_cancel]
    rw [a]
    exact (expandSHAAddress windows base).symm
  have ret : sha.mem.readSize .q (sha.regs.get .rsp) = (base + 1040#64) + 89#64 := by
    have word : sha.mem.readSize .q (sha.regs.get .rsp) = (expandCallSite before).rip + 5#64 := call.returnWord
    rw [word, setup.call.site, BitVec.add_assoc]
    rfl
  refine ⟨valid, seedIn, res.loaded, res.executable, ?_, ?_, ?_,
    ?_,
    fun p h => res.stackRead p (linkHeld p h), ?_, ?_, ?_, initial, call.live⟩
  · intro p h
    rcases h with ((source | code) | ret) | (dst | privateStack)
    · rw [input] at source
      exact res.stackCanonical p (support 1040 56 (by decide) p source)
    · exact res.textCanonical p code
    · exact res.stackCanonical p (linkHeld p ret)
    · exact res.stackCanonical p (digestHeld p dst)
    · exact res.stackCanonical p (frameHeld p privateStack)
  · have ample : 1416 ≤ sp.toNat := res.stackAvailable
    have lower : (384#64 : Val) ≤ sp := by
      rw [BitVec.le_def]
      change 384 ≤ sp.toNat
      omega
    rw [stack, BitVec.toNat_sub_of_le lower]
    change 1032 ≤ sp.toNat - 384
    omega
  · rw [stack]
    exact x86StackMod sp res.stackAvailable res.stackAligned 384 (by decide)
  · rw [link]
    exact regionSlice_valid (parentFrame root) 1032 8 res.stackValid (by change 1032 + 8 ≤ 1416; decide)
  · rw [link, frame]
    exact fun p both => regionSlices_disjoint _ 0 1032 1032 8 res.stackValid (by decide) (by change 1032 + 8 ≤ 1416; decide) p ⟨both.2, both.1⟩
  · rw [link, digest]
    exact regionSlices_disjoint _ 1032 8 1168 64 res.stackValid (by decide) (by change 1168 + 64 ≤ 1416; decide)
  · rw [ret]
    exact (entry.code.code 89 (by cases windows <;> decide +kernel)).1

private theorem callerSeed {windows base auth root} {seed : Vector UInt8 32}
    (entry : CallerExpandMemory windows base auth root)
    (geometry : CallerGeometry (x86Profile windows) base (root.regs.get .rsp)
      (root.regs.get .rdi) (root.regs.get .rsi))
    (rights : Crypto.HMACSHA256.X86_64.ScopedAuthority (publicKeyScope windows base root) auth)
    (bytes : ∀ i : Fin 32, root.mem.read (root.regs.get .rdi + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec) :
    ∀ i : Fin 32, (publicExpandEntry root).mem.read ((publicExpandEntry root).regs.get .rsi + BitVec.ofNat 64 i.val) =
      seed[i.val].toBitVec := by
  intro i
  have view := publicKeyExpandEntry_fromMemory entry.top
  obtain ⟨_, ran⟩ := publicKeyLinkedEntry_fromMemory (windows := windows) entry.top
  let p := root.regs.get .rdi + BitVec.ofNat 64 i.val
  have owned : (publicKeyScope windows base root).shared p :=
    Or.inr (Or.inr (Or.inl (caller_region_contains_offset _ geometry.seedValid i.val i.isLt)))
  have framed := ran.frame p (fun ev present write =>
    geometry.separates p owned ((ran.borrowed rights ev present).2.1 p write))
  exact (congrArg (fun a : Val => (publicExpandEntry root).mem.read (a + BitVec.ofNat 64 i.val)) view.seed).trans
    (framed.trans (bytes i))

theorem rootExpandLink {base auth root} (entry : PublicKeyEntryMemory base auth root) :
    (publicExpandEntry root).mem.readSize .q ((publicExpandEntry root).regs.get .rsp) = base + 32#64 := by
  have place := publicKeyExpandCall_fromEntry entry
  have ran := Crypto.SHA512Block.X86_64.seedCall_replays publicKeyImage base auth
    (publicExpandReady root) 27 publicExpandDisplacement (by decide) publicKey_decodes.2.2.1 place
  have h : (publicExpandEntry root).mem.readSize .q ((publicExpandEntry root).regs.get .rsp) =
      (publicExpandReady root).rip + 5#64 := ran.returnWord
  rw [h, place.site, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem reboundRootExpand {windows base auth root seed} (entry : CallerExpandMemory windows base auth root)
    (res : RootSHAResources windows base auth root)
    (geometry : CallerGeometry (x86Profile windows) base (root.regs.get .rsp)
      (root.regs.get .rdi) (root.regs.get .rsi))
    (rights : Crypto.HMACSHA256.X86_64.ScopedAuthority (publicKeyScope windows base root) auth)
    (bytes : ∀ i : Fin 32, root.mem.read (root.regs.get .rdi + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec) :
    ExpandAdmission windows base auth (publicExpandEntry root) seed := by
  let before := publicExpandEntry root
  have got := publicKeyExpandEntry_fromMemory entry.top
  have ready := publicExpand_seedSnapshot entry geometry
  have hash := reboundSHACaller entry res ready (callerSeed entry geometry rights bytes)
  have place := publicKeyExpand_entryMemory entry
  have same : imageBase windows base .expand = base + 1040#64 := by cases windows <;> rfl
  have dst : before.regs.get .rdi = before.regs.get .rsp + 8#64 := by
    have cut (p : Val) : p - 248#64 = p - 256#64 + 8#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    exact got.scalar.trans ((cut (root.regs.get .rsp)).trans (congrArg (· + 8#64) got.stack.symm))
  have dstFrame (j : Nat) (small : j < 32) :
      (parentFrame root).Contains (before.regs.get .rdi + BitVec.ofNat 64 j) := by
    have loc := got.scalar.trans (slotBase (root.regs.get .rsp) 248 1168 (by decide))
    rw [show before.regs.get .rdi = _ from loc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ res.stackValid _ (by change 1168 + j < 1416; omega)
  have saved (j : Nat) (small : j < 56) :
      (parentFrame root).Contains (savedBase before + BitVec.ofNat 64 j) := by
    have position : savedBase before = root.regs.get .rsp - 304#64 := by
      rw [savedBase, got.stack, BitVec.sub_sub]
      rfl
    rw [position, slotBase (root.regs.get .rsp) 304 1112 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ res.stackValid _ (by change 1112 + j < 1416; omega)
  have link : canonical (before.mem.readSize .q (before.regs.get .rsp)) = true := by
    rw [show before.mem.readSize .q (before.regs.get .rsp) = _ from rootExpandLink entry.top]
    exact (entry.top.code.code 32 (by decide +kernel)).1
  exact ⟨same.symm ▸ place, ready, hash, dst, link,
    fun j fit => ⟨res.stackCanonical _ (dstFrame j fit), res.stackRead _ (dstFrame j fit)⟩,
    fun j fit => ⟨res.stackCanonical _ (dstFrame j fit), res.stackWrite _ (dstFrame j fit)⟩,
    fun j fit => ⟨res.stackCanonical _ (saved j fit), res.stackRead _ (saved j fit)⟩⟩

end Crypto.Ed25519.PublicKey.X86_64.Rebound
