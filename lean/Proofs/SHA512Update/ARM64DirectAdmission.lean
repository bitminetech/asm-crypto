import Proofs.SHA512Update.ARM64Caller
import Proofs.SHA512Update.ARM64Direct

namespace Crypto.SHA512Update.ARM64

open Crypto.Baseline (Region BorrowScope)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Blocks (Addresses EntryMemory scope)
open Crypto.SHA512Blocks.ARM64.Caller
  (FullBorrow fullAddresses fullFrame fullCode fullConstants fullLink countStored)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.ARM64.Imported (canRead_write64 canWrite_write8 caller_region_read caller_region_write
  caller_region_contains_offset caller_outside_delta write64_cells_outside codeLoaded_of_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay subAligned)
open Crypto.ARM64.Imported (runDecoded)

def updateScope (base : Word) (entry : Arm64.State) (extent : Nat) : BorrowScope where
  shared p := (descriptorRegion entry extent).Contains p ∨ (codeRegion base).Contains p
  exclusive p := (initialContext entry).Contains p ∨ (initialFrame entry).Contains p

structure DirectSite (entry s : Arm64.State) (message : ByteList) (dataOffset : Nat) : Prop where
  stack : s.sp = entry.sp - 112#64
  context : s.readReg64 .x19 = entry.readReg64 .x0
  data : s.readReg64 .x20 = entry.readReg64 .x1 + BitVec.ofNat 64 (message.offset + dataOffset)
  aligned : (s.readReg64 .x20).toNat % 8 = 0
  length : dataOffset + 128 * (s.readReg64 .x2).toNat ≤ message.bytes.size

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem direct_admission {base : Word} {entry s : Arm64.State} {message : ByteList} {extent dataOffset : Nat}
    {events} (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (reached : LinkedReplay entry events s) (site : DirectSite entry s message dataOffset) :
    s.spAligned = true ∧ s.mem.canWrite (s.sp + 96#64) 8 = true ∧ FullBorrow base s := by
  let a := fullAddresses s
  let stack := initialFrame entry
  let ctx := initialContext entry
  let image := codeRegion base
  let input := descriptorRegion entry extent
  let blocks := (s.readReg64 .x2).toNat
  let offset := message.offset + dataOffset
  let frame := regionSlice stack 0 640
  let slot := regionSlice stack 736 8
  let hash := regionSlice ctx 0 64
  let data := regionSlice input offset (128 * blocks)
  let text := regionSlice image 544 932
  let table := regionSlice image 1480 640
  let link := regionSlice image 180 0
  have frameBase : stack.base = entry.sp - 752#64 := rfl
  have counter : a.countRegion = slot := by
    have address : s.sp + 96#64 = stack.base + BitVec.ofNat 64 736 := by rw [site.stack, frameBase]; bv_omega
    exact congrArg (fun p => (⟨p, 8⟩ : Region)) address
  have frameEq : fullFrame s = frame := by
    have address : s.sp - 640#64 = frame.base := by
      change s.sp - 640#64 = entry.sp - 752#64 + 0#64
      rw [site.stack]
      bv_omega
    exact congrArg (fun p => (⟨p, 640⟩ : Region)) address
  have hashEq : a.hashRegion = hash := by
    change (⟨s.readReg64 .x19, 64⟩ : Region) = ⟨entry.readReg64 .x0 + 0#64, 64⟩
    rw [BitVec.add_zero, site.context]
  have dataEq : a.dataRegion (s.readReg64 .x2) = data := by
    change (⟨s.readReg64 .x20, 128 * blocks⟩ : Region) = ⟨entry.readReg64 .x1 + BitVec.ofNat 64 offset, 128 * blocks⟩
    rw [site.data]
  have textEq : fullCode base = text := rfl
  have tabEq : fullConstants base = table := rfl
  have linkEq : fullLink base = link := rfl
  have sourceFits : offset + 128 * blocks ≤ input.bytes := by
    have ok := site.length
    have layout := caller.layout.2.2.2
    have off := caller.layout.2.2.1
    have extent := caller.messageFits
    change dataOffset + 128 * blocks ≤ message.bytes.size at ok
    change message.offset + dataOffset + 128 * blocks ≤ _
    exact Nat.le_trans (by omega : message.offset + dataOffset + 128 * blocks ≤ message.size) extent
  have fx : 0 + 640 ≤ stack.bytes := by change 640 ≤ 752; decide
  have sl : 736 + 8 ≤ stack.bytes := by change 744 ≤ 752; decide
  have hx : 0 + 64 ≤ ctx.bytes := by change 64 ≤ 200; decide
  have tx : 544 + 932 ≤ image.bytes := by change 1476 ≤ 2192; decide
  have tb : 1480 + 640 ≤ image.bytes := by change 2120 ≤ 2192; decide
  have lx : 180 + 0 ≤ image.bytes := by change 180 ≤ 2192; decide
  have slotValid := regionSlice_valid _ _ _ caller.frameValid sl
  have frameValid := regionSlice_valid _ _ _ caller.frameValid fx
  have hashValid := regionSlice_valid _ _ _ caller.contextValid hx
  have dataValid := regionSlice_valid _ _ _ caller.descriptorValid sourceFits
  have textValid := regionSlice_valid _ _ _ caller.imageValid tx
  have tableValid := regionSlice_valid _ _ _ caller.imageValid tb
  have linkValid := regionSlice_valid _ _ _ caller.imageValid lx
  have inCtx (p : Word) (h : hash.Contains p) : ctx.Contains p :=
    regionSlice_inside _ _ _ caller.contextValid hx p h
  have inFrame (p : Word) (h : frame.Contains p) : stack.Contains p :=
    regionSlice_inside _ _ _ caller.frameValid fx p h
  have inSlot (p : Word) (h : slot.Contains p) : stack.Contains p :=
    regionSlice_inside _ _ _ caller.frameValid sl p h
  have aligned : s.sp &&& 15#64 = 0#64 := by
    rw [site.stack]
    exact subAligned entry.sp 112 (by have := caller.stackSpace; omega) (by decide) (beq_iff_eq.mp caller.spAligned)
  have countAligned : a.count.toNat % 8 = 0 := by
    have nat := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and, show (15#64).toNat = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at nat
    change s.sp.toNat % 16 = 0 at nat
    change (s.sp + 96#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    change ((s.sp.toNat + 96) % 2^64) % 8 = 0
    omega
  have geometry : EntryMemory a (s.readReg64 .x2) (fullFrame s) (fullCode base)
      (fullConstants base) (fullLink base) := by
    have hashAligned : a.hash.toNat % 8 = 0 := by
      change (s.readReg64 .x19).toNat % 8 = 0
      rw [site.context]
      exact caller.contextAligned
    refine ⟨⟨hashAligned, site.aligned, countAligned⟩, hashEq ▸ hashValid, counter ▸ slotValid,
      dataEq ▸ dataValid, frameEq ▸ frameValid, textEq ▸ textValid, tabEq ▸ tableValid,
      linkEq ▸ linkValid, ?_, ?_⟩
    · intro p both
      exact caller.contextFrame p ⟨inCtx p (hashEq ▸ both.1), inFrame p (frameEq ▸ both.2)⟩
    · intro p shared written
      have exclusive (q : Region) (h : q.Contains p) (ctxApart : ctx.Disjoint q) (frameApart : stack.Disjoint q) :
          False := by
        rcases written with hctx | hframe
        · exact ctxApart p ⟨inCtx p (hashEq ▸ hctx), h⟩
        · exact frameApart p ⟨inFrame p (frameEq ▸ hframe), h⟩
      rcases shared with h | h | h | h | h
      · exact exclusive input (regionSlice_inside _ _ _ caller.descriptorValid sourceFits p (show data.Contains p from dataEq ▸ h))
          caller.contextDescriptor caller.frameDescriptor
      · rcases written with hctx | hframe
        · exact caller.contextFrame p ⟨inCtx p (hashEq ▸ hctx), inSlot p (show slot.Contains p from counter ▸ h)⟩
        · exact regionSlices_disjoint _ _ _ _ _ caller.frameValid (by decide : 0 + 640 ≤ 736) sl p
            ⟨show frame.Contains p from frameEq ▸ hframe, show slot.Contains p from counter ▸ h⟩
      · exact exclusive image (regionSlice_inside _ _ _ caller.imageValid tx p (show text.Contains p from textEq ▸ h))
          caller.contextImage caller.frameImage
      · exact exclusive image (regionSlice_inside _ _ _ caller.imageValid tb p (show table.Contains p from tabEq ▸ h))
          caller.contextImage caller.frameImage
      · have impossible : link.Contains p := linkEq ▸ h
        change _ ∧ p.toNat < link.base.toNat + 0 at impossible
        omega
  have value (p : Word) (inside : image.Contains p) :
      (countStored s).cells p = entry.mem.cells p := by
    have offFrame : ¬ stack.Contains p := fun cross => caller.frameImage p ⟨cross, inside⟩
    have offCtx : ¬ ctx.Contains p := fun cross => caller.contextImage p ⟨cross, inside⟩
    have range : ¬ slot.Contains p := fun cross => offFrame (inSlot p cross)
    have gap : 8 ≤ (p - a.count).toNat := by
      have away := caller_outside_delta slot slotValid p range
      have base : a.count = slot.base := congrArg Region.base counter
      rwa [base]
    exact (write64_cells_outside _ _ _ _ gap).trans
      (reached.frame_outside_exclusive permissions p (fun h => h.elim offCtx offFrame))
  have read (r : Region) (valid : r.Valid) (grant : ∀ p, r.Contains p → entry.mem.canRead p 1 = true)
      (off : Nat) (bound : off + 8 ≤ r.bytes) :
      (countStored s).canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
    canRead_write64 _ _ _ _ _ (reached.keepsReadable _ _ (caller_region_read _ _ valid grant off 8 bound))
  have write (r : Region) (valid : r.Valid) (grant : ∀ p, r.Contains p → entry.mem.canWrite p 1 = true)
      (off : Nat) (bound : off + 8 ≤ r.bytes) :
      (countStored s).canWrite (r.base + BitVec.ofNat 64 off) 8 = true := by
    have kept := reached.keepsWritable _ _ (caller_region_write _ _ valid grant off 8 bound)
    unfold countStored Arm64.Memory.write64
    simpa only [canWrite_write8] using kept
  have slotAddress : a.count = stack.base + BitVec.ofNat 64 736 := congrArg Region.base counter
  have writable : s.mem.canWrite (s.sp + 96#64) 8 = true := by
    change s.mem.canWrite a.count 8 = true
    rw [slotAddress]
    exact reached.keepsWritable _ _ (caller_region_write _ _ caller.frameValid caller.frameWrite 736 8 sl)
  have blockAddr : (blockProgram (fullCode base).base).CodeLoaded entry.mem := caller.blockCode
  have preservedText : (blockProgram (fullCode base).base).CodeLoaded (countStored s) := by
    apply codeLoaded_of_cells blockAddr
    intro i bound
    apply value
    change image.Contains (base + 544#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 544 = 544#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ caller.imageValid _ (by change 544 + i < 2192; change i < 932 at bound; omega)
  refine ⟨beq_iff_eq.mpr aligned, writable, geometry, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, preservedText⟩
  · change (countStored s).canRead a.count 8 = true
    rw [slotAddress]
    exact read stack caller.frameValid caller.frameRead 736 sl
  · intro i
    rw [frameEq]
    exact read frame frameValid (fun p h => caller.frameRead p (inFrame p h)) _ (by
      change 8 * i.val + 8 ≤ 640; have := i.isLt; omega)
  · intro i
    rw [frameEq]
    exact write frame frameValid (fun p h => caller.frameWrite p (inFrame p h)) _ (by
      change 8 * i.val + 8 ≤ 640; have := i.isLt; omega)
  · intro i
    change (countStored s).canRead (a.hashRegion.base + wordOffset i.val) 8 = true
    rw [hashEq]
    exact read hash hashValid (fun p h => caller.contextRead p (inCtx p h)) _ (by
      change 8 * i.val + 8 ≤ 64; have := i.isLt; omega)
  · intro i
    change (countStored s).canWrite (a.hashRegion.base + wordOffset i.val) 8 = true
    rw [hashEq]
    exact write hash hashValid (fun p h => caller.contextWrite p (inCtx p h)) _ (by
      change 8 * i.val + 8 ≤ 64; have := i.isLt; omega)
  · intro i fit
    change (countStored s).canRead ((a.dataRegion (s.readReg64 .x2)).base + BitVec.ofNat 64 i) 8 = true
    rw [dataEq]
    exact read data dataValid (fun p h => caller.descriptorRead p (regionSlice_inside _ _ _
      caller.descriptorValid sourceFits p h)) i fit
  · intro i
    rw [tabEq]
    exact read table tableValid (fun p h => caller.imageRead p (regionSlice_inside _ _ _
      caller.imageValid tb p h)) _ (by change 8 * i.val + 8 ≤ 640; have := i.isLt; omega)
  · intro i
    change (countStored s).read64 (base + 1480#64 + wordOffset i.val) = _
    rw [← caller.table i]
    apply read64_eq_of_cells
    intro j
    apply value
    unfold wordOffset
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← show BitVec.ofNat 64 1480 = 1480#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ caller.imageValid _
      (by change 1480 + (8 * i.val + j.val) < 2192; have := i.isLt; have := j.isLt; omega)

theorem fresh_direct_admission {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (empty : fill entry = 0#64) :
    (tailOnly entry).spAligned = true ∧
      (tailOnly entry).mem.canWrite ((tailOnly entry).sp + 96#64) 8 = true ∧ FullBorrow base (tailOnly entry) := by
  have front := described_replays caller.opening caller.descriptor
  have pc : (described entry).pc = base + 148#64 := by rw [front.cursor, if_pos empty]
  obtain ⟨⟨_, step⟩, gate, _⟩ := routeBlocks pc front.live front.text
  obtain ⟨_, before⟩ := front.path
  have ctx := gate.context.trans front.context
  have source := gate.source.trans front.source
  have src : (tailOnly entry).readReg64 .x20 =
      entry.readReg64 .x1 + BitVec.ofNat 64 message.offset := source.trans (by rw [messageStart, caller.encoded.offset])
  have aligned : ((tailOnly entry).readReg64 .x20).toNat % 8 = 0 := by
    rw [src, BitVec.toNat_add, BitVec.toNat_ofNat]
    have b := caller.descriptorAligned
    have o := caller.layout.2.1
    omega
  have fit : 128 * ((tailOnly entry).readReg64 .x2).toNat ≤ message.bytes.size := by
    have count : (tailOnly entry).readReg64 .x2 = messageCount entry >>> 7 :=
      gate.count.trans (congrArg (fun w : Word => w >>> (7 : Nat)) front.remaining)
    rw [count, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, caller.payload_count]
    omega
  have info : DirectSite entry (tailOnly entry) message 0 :=
    ⟨gate.stack.trans front.stack, ctx, by simpa only [Nat.add_zero] using src, aligned, by simpa only [Nat.zero_add] using fit⟩
  exact direct_admission caller permissions (before.append step) info

end Crypto.SHA512Update.ARM64
