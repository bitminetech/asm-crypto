import Proofs.HMACSHA256.RISCV64Frame
import Proofs.Ed25519Hash.RISCV64UpdateChild
import Proofs.Ed25519Hash.RISCV64Initialized

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem restricted_scope restricted_read
  restricted_write restricted_exec restricted_read8 restricted_read32 restricted_read64)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Update.RISCV64
open Crypto.SHA512CallerRebindImage.RISCV64 (update updateFetchSuffix)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def updateBase (base : Addr) := shaBase base + 176#64

structure UpdateText (base : Addr) (s : CPU) : Prop where
  aligned : (updateBase base).toNat % 8 = 0
  ram : RAMWindow (updateBase base) 2792
  code : CallerText update (updateBase base) (byteLength update + 2) s
  suffix : s.mem.read16 (updateBase base + BitVec.ofNat 64 (byteLength update)) = updateFetchSuffix
  blocks : CallerText Crypto.SHA512Blocks.Image.RISCV64 (updateBase base + 608#64) 1540 s
  table : ∀ i : Fin 80, s.mem.read64 (updateBase base + 2152#64 + wordOffset i.val) = roundConstant i

structure UpdateResources (base : Addr) (s : CPU) (message : ByteList) (extent : Nat) : Prop where
  pc : s.pc = updateBase base
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  contextAligned : (s.reg 10#5).toNat % 8 = 0
  descriptorAligned : (s.reg 11#5).toNat % 8 = 0
  stackRAM : RAMWindow (stackRegion s).base 864
  contextRAM : RAMWindow (contextRegion s).base 200
  descriptorRAM : RAMWindow (descriptorRegion s extent).base extent
  fits : message.size ≤ extent
  layout : message.WellFormed
  encoded : EncodedByteList s.mem (s.reg 11#5) message
  contextStack : (contextRegion s).Disjoint (stackRegion s)
  contextDescriptor : (contextRegion s).Disjoint (descriptorRegion s extent)
  contextCode : (contextRegion s).Disjoint (codeRegion (updateBase base))
  stackDescriptor : (stackRegion s).Disjoint (descriptorRegion s extent)
  stackCode : (stackRegion s).Disjoint (codeRegion (updateBase base))
  stackRead : ∀ p, (stackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion s).Contains p → s.mem.canWrite p 1 = true
  contextRead : ∀ p, (contextRegion s).Contains p → s.mem.canRead p 1 = true
  contextWrite : ∀ p, (contextRegion s).Contains p → s.mem.canWrite p 1 = true
  descriptorRead : ∀ p, (descriptorRegion s extent).Contains p → s.mem.canRead p 1 = true
  imageRead : ∀ p, (codeRegion (updateBase base)).Contains p → s.mem.canRead p 1 = true
  returnEven : (s.reg 1#5).toNat % 2 = 0
  text : UpdateText base s

private theorem updateTextView {base : Addr} {s : CPU} {extent : Nat}
    {image : List (Array UInt8)} {address : Addr} {size : Nat}
    (text : CallerText image address size s)
    (held : ∀ j < size, (codeRegion (updateBase base)).Contains (address + BitVec.ofNat 64 j)) :
    CallerText image address size (updateView (updateBase base) s extent) := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro i hi
    change UInt8.ofBitVec ((restrictMem _ s.mem).read8 _) = _
    rw [restricted_read8]
    exact text.loaded i hi
  · exact (restricted_exec (scope := updateScope (updateBase base) s extent) (fun j hj => .inl (.inr (held j hj)))).trans text.exec

theorem UpdateResources.admit {base : Addr} {s : CPU} {message : ByteList} {extent : Nat}
    (c : UpdateResources base s message extent) :
    CallerMemory (updateBase base) (updateView (updateBase base) s extent) message extent := by
  let sc := updateScope (updateBase base) s extent
  let v := updateView (updateBase base) s extent
  have read (p : Addr) (h : sc.protected p) :
      (restrictMem sc s.mem).canRead p 1 = s.mem.canRead p 1 :=
    restricted_read (fun i hi => by
      have zero : i = 0 := by omega
      simpa [zero] using h)
  have write (p : Addr) (h : sc.exclusive p) :
      (restrictMem sc s.mem).canWrite p 1 = s.mem.canWrite p 1 :=
    restricted_write (fun i hi => by
      have zero : i = 0 := by omega
      simpa [zero] using h)
  have codeValid : (codeRegion (updateBase base)).Valid := c.text.ram.noWrap
  refine ⟨c.pc, c.text.aligned, c.stackAligned, c.contextAligned, c.descriptorAligned,
    c.stackRAM, c.contextRAM, c.descriptorRAM, c.text.ram, c.fits, c.layout, ?_,
    c.contextStack, c.contextDescriptor, c.contextCode, c.stackDescriptor, c.stackCode,
    fun p h => (read p (.inr (.inr h))).trans (c.stackRead p h),
    fun p h => (write p (.inr h)).trans (c.stackWrite p h),
    fun p h => (read p (.inr (.inl h))).trans (c.contextRead p h),
    fun p h => (write p (.inl h)).trans (c.contextWrite p h),
    fun p h => (read p (.inl (.inl h))).trans (c.descriptorRead p h),
    fun p h => (read p (.inl (.inr h))).trans (c.imageRead p h),
    restricted_scope sc s.mem, c.returnEven, ?_, ?_, ?_, ?_⟩
  · exact ⟨(restricted_read64 _ _ _).trans c.encoded.size, (restricted_read64 _ _ _).trans c.encoded.offset,
      (restricted_read64 _ _ _).trans c.encoded.count, fun i => (restricted_read8 _ _ _).trans (c.encoded.bytes i)⟩
  · apply updateTextView c.text.code
    intro j fit
    have len : byteLength update + 2 ≤ 2792 := by decide +kernel
    exact caller_region_contains_offset _ codeValid j (by change j < 2792; omega)
  · change (restrictMem sc s.mem).read16 _ = _
    simp only [Arm64.Memory.read16, restricted_read8]
    exact c.text.suffix
  · apply updateTextView c.text.blocks
    intro j fit
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 608 = 608#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ codeValid _ (by change 608 + j < 2792; omega)
  · intro i
    change (restrictMem sc s.mem).read64 _ = _
    rw [restricted_read64]
    exact c.text.table i

open Crypto.Ed25519.PublicKey.RISCV64 (forwardEven)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.ARM64.Imported (caller_region_read read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def fullFrame (s : CPU) : Region := ⟨s.reg 2#5 - 1280#64, 1280⟩

def childFrame (s : CPU) : Region := regionSlice (fullFrame s) 0 864

def contextFrame (s : CPU) : Region := regionSlice (fullFrame s) 864 200

def prefixDescFrame (s : CPU) : Region := regionSlice (fullFrame s) 1072 88

theorem frameBase_eq (s : CPU) : frameBase s = (fullFrame s).base + 864#64 := by
  change s.reg 2#5 - 416#64 = s.reg 2#5 - 1280#64 + 864#64
  bv_omega

set_option maxRecDepth 8192 in
theorem UpdateText.keep {base : Addr} {s out : CPU} {P : Addr → Prop} {events}
    (text : UpdateText base s) (path : BorrowedSailTrace P s events out)
    (fixed : ∀ p, (codeRegion (updateBase base)).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    UpdateText base out := by
  have valid : (codeRegion (updateBase base)).Valid := text.ram.noWrap
  refine ⟨text.aligned, text.ram, text.code.native path, ?_, text.blocks.native path, ?_⟩
  · have suffixByte (i : Nat) (fit : i < 2) :
        out.mem.read8 (updateBase base + BitVec.ofNat 64 (byteLength update) + BitVec.ofNat 64 i) =
        s.mem.read8 (updateBase base + BitVec.ofNat 64 (byteLength update) + BitVec.ofNat 64 i) := by
      apply read8_of_cell
      apply path.keepsUnwritable
      apply fixed
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset (codeRegion (updateBase base)) valid _ (by
        have len : byteLength update + 2 ≤ 2792 := by decide +kernel
        change byteLength update + i < 2792
        omega)
    unfold Arm64.Memory.read16
    rw [suffixByte 0 (by decide), suffixByte 1 (by decide)]
    exact text.suffix
  · intro i
    refine Eq.trans ?_ (text.table i)
    apply read64_eq_of_cells
    intro j
    apply path.keepsUnwritable
    apply fixed
    simp only [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    change (codeRegion (updateBase base)).Contains (updateBase base + BitVec.ofNat 64 (2152 + 8 * i.val + j.val))
    exact caller_region_contains_offset (codeRegion (updateBase base)) valid _ (by
      have := i.isLt
      have := j.isLt
      change 2152 + 8 * i.val + j.val < 2792
      omega)

structure UpdateLink (base : Addr) (s : CPU) : Prop where
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  frameRAM : RAMWindow (fullFrame s).base 1280
  frameRead : ∀ p, (fullFrame s).Contains p → s.mem.canRead p 1 = true
  frameWrite : ∀ p, (fullFrame s).Contains p → s.mem.canWrite p 1 = true
  frameImage : (fullFrame s).Disjoint (codeRegion (updateBase base))
  imageFixed : ∀ p, (codeRegion (updateBase base)).Contains p →
    ((s.mem.perm p).w && !(s.mem.perm p).x) = false
  imageRead : ∀ p, (codeRegion (updateBase base)).Contains p → s.mem.canRead p 1 = true
  text : UpdateText base s

structure UpdateDescriptor (s : CPU) (address : Addr) (extent : Nat) : Prop where
  ram : RAMWindow address extent
  aligned : address.toNat % 8 = 0
  context : (contextFrame s).Disjoint ⟨address, extent⟩
  stack : (childFrame s).Disjoint ⟨address, extent⟩
  readable : ∀ p, (Region.mk address extent).Contains p → s.mem.canRead p 1 = true

theorem contextMem {s out : CPU} (context : out.reg 10#5 = frameBase s) :
    contextRegion out = contextFrame s := by
  unfold contextRegion contextFrame regionSlice
  rw [context, frameBase_eq]

theorem stackMem {s out : CPU} (stack : out.reg 2#5 = frameBase s) :
    stackRegion out = childFrame s := by
  unfold stackRegion childFrame regionSlice
  rw [stack, frameBase_eq, BitVec.add_sub_cancel]
  simp

theorem UpdateLink.resources {base : Addr} {s out : CPU} {P : Addr → Prop} {events}
    {message : ByteList} {address : Addr} {extent : Nat} (c : UpdateLink base s)
    (prior : BorrowedSailTrace P s events out) (pc : out.pc = updateBase base)
    (sp : out.reg 2#5 = frameBase s) (ctx : out.reg 10#5 = frameBase s)
    (desc : out.reg 11#5 = address) (descriptor : UpdateDescriptor s address extent)
    (layout : message.WellFormed) (fits : message.size ≤ extent)
    (encoded : EncodedByteList out.mem address message) (returnEven : (out.reg 1#5).toNat % 2 = 0) :
    UpdateResources base out message extent := by
  have stack := stackMem sp
  have state := contextMem ctx
  have input : descriptorRegion out extent = ⟨address, extent⟩ := by rw [descriptorRegion, desc]
  have valid : (fullFrame s).Valid := c.frameRAM.noWrap
  have capacity : (fullFrame s).bytes = 1280 := rfl
  have stackInside p (hit : (stackRegion out).Contains p) : (fullFrame s).Contains p := by
    rw [stack] at hit
    exact regionSlice_inside _ 0 864 valid (by rw [capacity]; decide) p hit
  have stateInside p (hit : (contextRegion out).Contains p) : (fullFrame s).Contains p := by
    rw [state] at hit
    exact regionSlice_inside _ 864 200 valid (by rw [capacity]; decide) p hit
  have stackAligned : (out.reg 2#5).toNat % 16 = 0 := sp ▸ frameAligned s c.stackAligned
  refine ⟨pc, stackAligned, ?_, desc ▸ descriptor.aligned, ?_, ?_, ?_, fits,
    layout, desc ▸ encoded, ?_, ?_, disjoint_subsets c.frameImage stateInside (fun _ h => h), ?_,
    disjoint_subsets c.frameImage stackInside (fun _ h => h), ?_, ?_, ?_, ?_, ?_, ?_, returnEven,
    c.text.keep prior c.imageFixed⟩
  · rw [ctx, ← sp]
    omega
  · rw [stack]
    simpa [childFrame, regionSlice] using c.frameRAM.prefix (show 864 ≤ 1280 by decide)
  · rw [state]
    exact c.frameRAM.offset (k := 864) (by decide) (by decide)
  · rw [input]
    exact descriptor.ram
  · rw [state, stack]
    intro p hit
    exact regionSlices_disjoint (fullFrame s) 0 864 864 200 valid (by decide)
      (by rw [capacity]; decide) p ⟨hit.2, hit.1⟩
  · rw [state, input]
    exact descriptor.context
  · rw [stack, input]
    exact descriptor.stack
  · intro p h
    exact prior.keepsRead _ _ (c.frameRead _ (stackInside _ h))
  · intro p h
    exact (allPerm_eq_of_perm prior.permissions _ _ _).trans (c.frameWrite _ (stackInside _ h))
  · intro p h
    exact prior.keepsRead _ _ (c.frameRead _ (stateInside _ h))
  · intro p h
    exact (allPerm_eq_of_perm prior.permissions _ _ _).trans (c.frameWrite _ (stateInside _ h))
  · intro p h
    exact prior.keepsRead _ _ (descriptor.readable _ (input ▸ h))
  · intro p h
    exact prior.keepsRead _ _ (c.imageRead _ h)

theorem UpdateLink.prefixDescriptor {base : Addr} {s : CPU} (c : UpdateLink base s) :
    UpdateDescriptor s (descriptorAddress s) 88 := by
  have address : descriptorAddress s = (prefixDescFrame s).base := by
    rw [descriptorAddress, frameBase_eq, prefixDescFrame, regionSlice, BitVec.add_assoc]
    rfl
  have valid : (fullFrame s).Valid := c.frameRAM.noWrap
  have capacity : (fullFrame s).bytes = 1280 := rfl
  have shape : (Region.mk (descriptorAddress s) 88) = prefixDescFrame s := by rw [address]; rfl
  refine ⟨address.symm ▸ c.frameRAM.offset (k := 1072) (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · unfold descriptorAddress
    exact aligned_add _ _ (by have := frameAligned s c.stackAligned; omega) (by decide)
  · rw [shape]
    exact regionSlices_disjoint _ 864 200 1072 88 valid (by decide) (by rw [capacity]; decide)
  · rw [shape]
    exact regionSlices_disjoint _ 0 864 1072 88 valid (by decide) (by rw [capacity]; decide)
  · intro p hit
    rw [shape] at hit
    exact c.frameRead _ (regionSlice_inside _ 1072 88 valid (by rw [capacity]; decide) p hit)

end Crypto.Ed25519.Hash.RISCV64
