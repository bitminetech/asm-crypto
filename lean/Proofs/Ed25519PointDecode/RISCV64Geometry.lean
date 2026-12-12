import Proofs.Ed25519PointDecode.RISCV64OriginalABI

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea fieldAt)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside alignedOffset disjointSlices)
open Crypto.Ed25519.PointEncode.RISCV64 (areaAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def storageArea (s : CPU) : Region := ⟨s.reg 2#5 - 736#64, 736⟩
def callOutput (s : CPU) : Region := ⟨s.reg 11#5, 128⟩
def literalArea (base : Addr) (off : Nat) : Region := ⟨base + BitVec.ofNat 64 off, 32⟩

structure LinkedFields (base : Addr) (s : CPU) : Prop where
  wrapper : CallerText linkedText base 590 s
  addition : CallerText Crypto.Ed25519.Add.RISCV64.instructions (childBase base .add) 170 s
  subtraction : CallerText Crypto.Ed25519.Sub.RISCV64.instructions (childBase base .sub) 200 s
  freeze : CallerText Crypto.Ed25519.Freeze.riscvInstructions (childBase base .freeze) 186 s
  multiplication : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (childBase base .mul) 670 s
  power : CallerText Crypto.Ed25519.FePow.RISCV64.instructions (childBase base .pow) 196 s

def linkedAreas (base : Addr) : List Region :=
  [⟨base, 590⟩, ⟨childBase base .add, 170⟩, ⟨childBase base .sub, 200⟩,
   ⟨childBase base .freeze, 186⟩, ⟨childBase base .mul, 670⟩, ⟨childBase base .pow, 196⟩]

structure DecoderGeometry (base : Addr) (root : BorrowScope) (s : CPU) : Prop where
  baseAligned : base.toNat % 8 = 0
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stackFits : 736 ≤ (s.reg 2#5).toNat
  stack : ByteArea s (storageArea s).base 736
  input : RAMWindow (inputArea s).base 32
  inputAligned : (inputArea s).base.toNat % 8 = 0
  inputRead : ∀ p, (inputArea s).Contains p → s.mem.canRead p 1 = true
  output : RAMWindow (callOutput s).base 128
  outputAligned : (callOutput s).base.toNat % 8 = 0
  outputWrite : ∀ p, (callOutput s).Contains p → s.mem.canWrite p 1 = true
  literals : ∀ off, SourceSlot (.literal off) → RAMWindow (literalArea base off).base 32
  literalRead : ∀ off, SourceSlot (.literal off) → ∀ p, (literalArea base off).Contains p → s.mem.canRead p 1 = true
  exactLiterals : ∀ off, SourceSlot (.literal off) →
    fieldAt s (literalArea base off).base = literalValue fieldOperations off
  linked : LinkedFields base s
  stackInput : (storageArea s).Disjoint (inputArea s)
  stackOutput : (storageArea s).Disjoint (callOutput s)
  inputOutput : (inputArea s).Disjoint (callOutput s)
  stackCode : ∀ code ∈ linkedAreas base, (storageArea s).Disjoint code
  outputCode : ∀ code ∈ linkedAreas base, (callOutput s).Disjoint code
  stackLiteral : ∀ off, SourceSlot (.literal off) → (storageArea s).Disjoint (literalArea base off)
  outputLiteral : ∀ off, SourceSlot (.literal off) → (callOutput s).Disjoint (literalArea base off)
  rights : ScopedPermissions root s.mem
  protection : ∀ p, root.protected p → RAMWindow p 1
  stackScope : ∀ p, (storageArea s).Contains p → root.exclusive p
  outputScope : ∀ p, (callOutput s).Contains p → root.exclusive p

theorem stackBaseOffset (s : CPU) :
    (frameArea s).base = (storageArea s).base + 272#64 := by
  unfold frameArea storageArea
  dsimp only
  bv_omega

theorem frameInStorage (s : CPU) : frameArea s = slice (storageArea s) 272 464 := by
  unfold slice
  exact congrArg (fun p => (⟨p, 464⟩ : Region)) (stackBaseOffset s)

theorem workingFrame {original state : CPU} (sp : state.reg 2#5 = (frameArea original).base) :
    (⟨state.reg 2#5, 352⟩ : Region) = slice (storageArea original) 272 352 := by
  unfold slice
  exact congrArg (fun p => (⟨p, 352⟩ : Region)) (sp.trans (stackBaseOffset original))

theorem powerStorage {original state : CPU} (sp : state.reg 2#5 = (frameArea original).base) :
    powerScratch state = slice (storageArea original) 0 272 := by
  unfold slice powerScratch
  rw [sp, stackBaseOffset]
  simp only [BitVec.add_zero]
  congr 1
  bv_omega

theorem multiplyStorage {original state : CPU} (sp : state.reg 2#5 = (frameArea original).base) :
    multiplyScratch state = slice (storageArea original) 208 64 := by
  unfold slice multiplyScratch
  rw [sp, stackBaseOffset]
  congr 1
  bv_omega

theorem saveInStorage (s : CPU) : saveArea s = slice (storageArea s) 624 104 := by
  have base : (saveArea s).base = (storageArea s).base + 624#64 := by
    change s.reg 2#5 - 112#64 = s.reg 2#5 - 736#64 + 624#64
    bv_omega
  exact congrArg (fun p => (⟨p, 104⟩ : Region)) base

theorem DecoderGeometry.savedOutsideLocals {base : Addr} {root : BorrowScope} {s : CPU}
    (c : DecoderGeometry base root s) {p : Addr} (saved : (saveArea s).Contains p) :
    ¬(⟨(frameArea s).base, 352⟩ : Region).Contains p := by
  rw [show (⟨(frameArea s).base, 352⟩ : Region) = slice (storageArea s) 272 352 from
    congrArg (fun p => (⟨p, 352⟩ : Region)) (stackBaseOffset s)]
  rw [saveInStorage] at saved
  exact fun hit => disjointSlices (lo := 272) (hi := 624) (lowCount := 352) (highCount := 104)
    c.stack.ram.noWrap (by change _ ≤ 736; decide) (by change _ ≤ 736; decide) (by decide) (by decide) (by decide) p ⟨hit, saved⟩

theorem DecoderGeometry.savedOutsideNested {base : Addr} {root : BorrowScope} {original state : CPU}
    (c : DecoderGeometry base root original) (sp : state.reg 2#5 = (frameArea original).base)
    {p : Addr} (saved : (saveArea original).Contains p) : ¬(powerScratch state).Contains p := by
  rw [powerStorage sp, saveInStorage] at *
  exact fun hit => disjointSlices (lo := 0) (hi := 624) (lowCount := 272) (highCount := 104)
    c.stack.ram.noWrap (by change _ ≤ 736; decide) (by change _ ≤ 736; decide) (by decide) (by decide) (by decide) p ⟨hit, saved⟩


open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct)

theorem DecoderGeometry.fromEntry {base : Addr} {root : BorrowScope} {original state : CPU}
    {events : List (List Access)} (c : DecoderGeometry base root original)
    (path : BorrowedSailTrace root.protected original events state)
    (sp : state.reg 2#5 = (frameArea original).base) :
    PrefixContext base root state := by
  let frame : Region := ⟨state.reg 2#5, 352⟩
  let allStack := storageArea original
  have frameWindow : RAMWindow frame.base 352 := by
    change RAMWindow (state.reg 2#5) 352
    rw [sp, stackBaseOffset]
    exact c.stack.ram.offset (by decide : 272 + 352 ≤ 736) (by decide)
  have frameInside (p : Addr) (h : frame.Contains p) : allStack.Contains p := by
    rw [show frame = _ from workingFrame sp] at h
    exact slice_inside c.stack.ram.noWrap (by change 272 + 352 ≤ 736; decide) (by decide) p h
  have nestedInside (p : Addr) (h : (powerScratch state).Contains p) : allStack.Contains p := by
    rw [powerStorage sp] at h
    exact slice_inside c.stack.ram.noWrap (by change 0 + 272 ≤ 736; decide) (by decide) p h
  have mulInside (p : Addr) (h : (multiplyScratch state).Contains p) : allStack.Contains p := by
    rw [multiplyStorage sp] at h
    exact slice_inside c.stack.ram.noWrap (by change 208 + 64 ≤ 736; decide) (by decide) p h
  have frameCode (r : Region) (h : r ∈ linkedAreas base) : frame.Disjoint r :=
    fun p both => c.stackCode r h p ⟨frameInside p both.1, both.2⟩
  have nestedCode (r : Region) (h : r ∈ linkedAreas base) : (powerScratch state).Disjoint r :=
    fun p both => c.stackCode r h p ⟨nestedInside p both.1, both.2⟩
  have stackRights (p : Addr) (h : allStack.Contains p) :
      state.mem.canRead p 1 = true ∧ state.mem.canWrite p 1 = true := by
    obtain ⟨r, w⟩ := areaAccess c.stack p h
    exact ⟨path.keepsRead p 1 r, (allPerm_eq_of_perm path.permissions _ p 1).trans w⟩
  have frameAligned : (state.reg 2#5).toNat % 16 = 0 := by
    rw [sp]
    change (original.reg 2#5 - 464#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le (show 464#64 ≤ original.reg 2#5 by
      change 464 ≤ (original.reg 2#5).toNat; have := c.stackFits; omega)]
    have h := c.stackAligned
    change ((original.reg 2#5).toNat - 464) % 16 = 0
    have := c.stackFits
    omega
  have nestedRAM : RAMWindow (powerScratch state).base 272 := by
    rw [powerStorage sp]
    simpa only [slice, BitVec.add_zero] using c.stack.ram.prefix (by decide : 272 ≤ 736)
  have nestedAligned : (powerScratch state).base.toNat % 8 = 0 := by
    rw [powerStorage sp]
    simpa only [slice, BitVec.add_zero] using c.stack.aligned
  have nestedApart : (powerScratch state).Disjoint frame := by
    rw [powerStorage sp, show frame = _ from workingFrame sp]
    exact disjointSlices (lo := 0) (hi := 272) (lowCount := 272) (highCount := 352)
      c.stack.ram.noWrap (by change 0 + 272 ≤ 736; decide) (by change 272 + 352 ≤ 736; decide)
        (by decide) (by decide) (by decide)
  have localRAM (a : Argument) (valid : LocalSlot a) : RAMWindow (a.address base state) 32 := by
    cases a with
    | stack off => exact frameWindow.offset valid.2 (by decide)
    | literal | regOffset => exact False.elim valid
  have sourceRAM (a : Argument) (valid : SourceSlot a) : RAMWindow (a.address base state) 32 := by
    cases a with
    | stack off => exact localRAM (.stack off) valid
    | literal off => exact c.literals off valid
    | regOffset => exact False.elim valid
  have place : PrefixFieldPlacement base state := {
    stack := frameWindow.noWrap
    stackAligned := frameAligned
    stackReadable := fun p h => (stackRights p (frameInside p h)).1
    stackWritable := fun p h => (stackRights p (frameInside p h)).2
    baseAligned := c.baseAligned
    literalFits := fun off fit => (c.literals off fit).noWrap
    literalReadable := fun off fit p h => path.keepsRead p 1 (c.literalRead off fit p h)
    stackLiteral := fun off fit p h => c.stackLiteral off fit p ⟨frameInside p h.1, h.2⟩ }
  have localSource (a : Argument) (valid : SourceSlot a) :
      (powerScratch state).Disjoint (fieldRegion (a.address base state)) := by
    cases a with
    | stack off =>
      intro p h
      exact nestedApart p ⟨h.1, localField_inside state frameWindow.noWrap off valid.2 p h.2⟩
    | literal off =>
      intro p h
      exact c.stackLiteral off valid p ⟨nestedInside p h.1, h.2⟩
    | regOffset => exact False.elim valid
  have nestedFits : 272 ≤ (state.reg 2#5).toNat := by
    rw [sp]
    change 272 ≤ (original.reg 2#5 - 464#64).toNat
    rw [BitVec.toNat_sub_of_le (show 464#64 ≤ original.reg 2#5 by
      change 464 ≤ (original.reg 2#5).toNat; have := c.stackFits; omega)]
    change 272 ≤ (original.reg 2#5).toNat - 464
    have := c.stackFits
    omega
  have sourceScope (off : Nat) (h : SourceSlot (.literal off)) (p : Addr)
      (member : (literalArea base off).Contains p) : root.protected p := by
    have read := c.literalRead off h p member
    have perm : (original.mem.perm p).r = true := by
      simp only [Arm64.Memory.canRead, Bool.and_eq_true, Arm64.Memory.allPerm,
        BitVec.add_zero, Bool.and_true] at read
      exact read.1
    exact c.rights.read p perm
  have execScope {image : List (Array UInt8)} {addr : Addr} {len : Nat}
      (imagePlaced : CallerText image addr len original) (p : Addr) (member : (⟨addr, len⟩ : Region).Contains p) :
      root.protected p := by
    let i := p.toNat - addr.toNat
    have span : addr.toNat ≤ p.toNat ∧ p.toNat < addr.toNat + len := member
    have fit : i < len := by dsimp [i]; omega
    have value : p = addr + BitVec.ofNat 64 i := (address_reconstruct _ _).symm.trans
      (by rw [BitVec.toNat_sub_of_le (show addr ≤ p from span.1)])
    rw [value]
    exact c.rights.exec _ ((allPerm_true_iff _ _ _ _).mp imagePlaced.exec i fit)
  have mulValid : (multiplyScratch state).Valid := by
    rw [multiplyStorage sp]
    exact slice_valid c.stack.ram.noWrap (by change 208 + 64 ≤ 736; decide) (by decide)
  exact {
    placement := place
    rights := c.rights.preserved path.permissions
    rootRAM := c.protection
    wrapper := c.linked.wrapper.native path
    addition := c.linked.addition.native path
    subtraction := c.linked.subtraction.native path
    freeze := c.linked.freeze.native path
    multiplication := c.linked.multiplication.native path
    power := c.linked.power.native path
    separateAdd := frameCode _ (by simp [linkedAreas])
    separateSub := frameCode _ (by simp [linkedAreas])
    separateFreeze := frameCode _ (by simp [linkedAreas])
    mulScratch := {
      valid := mulValid
      left := fun a h p hits => localSource a h p ⟨multiplyScratch_inside state nestedFits p hits.1, hits.2⟩
      out := fun p hits => nestedApart p ⟨multiplyScratch_inside state nestedFits p hits.1, hits.2⟩
      code := fun p hits => c.stackCode _ (by simp [linkedAreas]) p ⟨mulInside p hits.1, hits.2⟩
      read := fun p h => (stackRights p (mulInside p h)).1
      write := fun p h => (stackRights p (mulInside p h)).2 }
    powScratch := {
      extent := nestedFits
      area := ⟨nestedRAM, nestedAligned,
        fun j h => (stackRights _ (nestedInside _ (caller_region_contains_offset
          (powerScratch state) nestedRAM.noWrap j h))).1,
        fun j h => (stackRights _ (nestedInside _ (caller_region_contains_offset
          (powerScratch state) nestedRAM.noWrap j h))).2⟩
      inputs := localSource
      locals := nestedApart
      code := nestedCode _ (by simp [linkedAreas])
      multiplier := nestedCode _ (by simp [linkedAreas])
      keepsCode := frameCode _ (by simp [linkedAreas])
      keepsMultiplier := frameCode _ (by simp [linkedAreas]) }
    sourceRAM := sourceRAM
    localRAM := localRAM
    powInside := fun p hit => by
      rcases hit with hp | hm | hs | he | hn
      · exact execScope c.linked.power p hp
      · exact execScope c.linked.multiplication p hm
      · exact .inr (c.stackScope p (frameInside p hs))
      · exact sourceScope exponentOffset (by decide) p he
      · exact .inr (c.stackScope p (nestedInside p hn)) }

end Crypto.Ed25519.PointDecode.RISCV64
