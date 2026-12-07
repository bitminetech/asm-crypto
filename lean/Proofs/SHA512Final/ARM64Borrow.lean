import Proofs.SHA512Final.ARM64Entry
import Proofs.SHA512Blocks.ARM64OrdinaryFinalBorrow

namespace Crypto.SHA512Final.ARM64

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks (Addresses)
open Crypto.SHA512Blocks.ARM64 (EntryRanges)

def imageRegion (base : Word) : Region := ⟨base, 2352⟩

structure BorrowGeometry (base : Word) (s : Arm64.State) (input : Input) : Prop
    extends OpeningEntry (base + 464#64) s input where
  imageValid : (imageRegion base).Valid
  stateImage : (stateRegion s).Disjoint (imageRegion base)
  stackImage : (stackRegion s).Disjoint (imageRegion base)
  stateFullStack : (stateRegion s).Disjoint (stackRegion s)

def blockAddresses (base : Word) (s : Arm64.State) : Addresses :=
  ⟨s.readReg64 .x0, s.readReg64 .x0 + 72#64, base + 2344#64⟩

def blockFrame (s : Arm64.State) : Region := regionSlice (stackRegion s) 0 640
def blockText (base : Word) : Region := regionSlice (imageRegion base) 704 932
def blockTable (base : Word) : Region := regionSlice (imageRegion base) 1640 640

theorem blockGeometry {base s input} (entry : BorrowGeometry base s input) (ret : Word) :
    EntryRanges (blockAddresses base s) 1#64 (blockFrame s) (blockText base)
      (blockTable base) ⟨ret, 0⟩ := by
  let a := blockAddresses base s
  let ctx := stateRegion s
  let stack := stackRegion s
  let image := imageRegion base
  have hash : a.hashRegion = regionSlice ctx 0 64 := by
    simp [a, ctx, Addresses.hashRegion, blockAddresses, stateRegion, regionSlice]
  have data : a.dataRegion 1#64 = regionSlice ctx 72 128 := rfl
  have pointer : a.countRegion = regionSlice image 2344 8 := rfl
  have hashFits : 0 + 64 ≤ ctx.bytes := by change 0 + 64 ≤ 200; decide
  have dataFits : 72 + 128 ≤ ctx.bytes := by change 72 + 128 ≤ 200; decide
  have frameFits : 0 + 640 ≤ stack.bytes := by change 0 + 640 ≤ 736; decide
  have countFits : 2344 + 8 ≤ image.bytes := by change 2344 + 8 ≤ 2352; decide
  have textFits : 704 + 932 ≤ image.bytes := by change 704 + 932 ≤ 2352; decide
  have tableFits : 1640 + 640 ≤ image.bytes := by change 1640 + 640 ≤ 2352; decide
  have hashInside (p : Word) (h : a.hashRegion.Contains p) : ctx.Contains p :=
    regionSlice_inside ctx 0 64 entry.stateValid hashFits p (hash ▸ h)
  have frameInside (p : Word) (h : (blockFrame s).Contains p) : stack.Contains p :=
    regionSlice_inside stack 0 640 entry.stackValid frameFits p h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Nat.le_of_lt ret.isLt, ?_, ?_⟩
  · rw [hash]
    exact regionSlice_valid ctx 0 64 entry.stateValid hashFits
  · rw [pointer]
    exact regionSlice_valid image 2344 8 entry.imageValid countFits
  · rw [data]
    exact regionSlice_valid ctx 72 128 entry.stateValid dataFits
  · exact regionSlice_valid stack 0 640 entry.stackValid frameFits
  · exact regionSlice_valid image 704 932 entry.imageValid textFits
  · exact regionSlice_valid image 1640 640 entry.imageValid tableFits
  · intro p ⟨state, frame⟩
    exact entry.stateFullStack p ⟨hashInside p state, frameInside p frame⟩
  · intro p shared exclusive
    have noImage (h : image.Contains p) : False := by
      rcases exclusive with state | frame
      · exact entry.stateImage p ⟨hashInside p state, h⟩
      · exact entry.stackImage p ⟨frameInside p frame, h⟩
    rcases shared with bytes | ptr | text | table | link
    · have inside : (regionSlice ctx 72 128).Contains p := data ▸ bytes
      rcases exclusive with state | frame
      · exact regionSlices_disjoint ctx 0 64 72 128 entry.stateValid (by decide) dataFits p
          ⟨hash ▸ state, inside⟩
      · exact entry.stateFullStack p ⟨regionSlice_inside ctx 72 128 entry.stateValid dataFits p inside,
          frameInside p frame⟩
    · exact noImage (regionSlice_inside image 2344 8 entry.imageValid countFits p (pointer ▸ ptr))
    · exact noImage (regionSlice_inside image 704 932 entry.imageValid textFits p text)
    · exact noImage (regionSlice_inside image 1640 640 entry.imageValid tableFits p table)
    · exact (Nat.not_lt_of_ge link.1) link.2

end Crypto.SHA512Final.ARM64

namespace Crypto.SHA512Final.ARM64

open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks (Addresses)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Blocks.ARM64 (Subcall addresses frame constants code link countValue snapshot_data)

def scope (base : Word) (s : Arm64.State) : BorrowScope :=
  ⟨(imageRegion base).Contains,
    fun p => (stateRegion s).Contains p ∨ (digestRegion s).Contains p ∨ (stackRegion s).Contains p⟩

structure BorrowEntry (base : Word) (s : Arm64.State) (input : Input) : Prop
    extends BorrowGeometry base s input where
  permissions : ScopedPermissions (scope base s) s.mem
  digestImage : (digestRegion s).Disjoint (imageRegion base)
  stateRead : ∀ p, (stateRegion s).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (stackRegion s).Contains p → s.mem.canRead p 1 = true
  imageRead : ∀ p, (imageRegion base).Contains p → s.mem.canRead p 1 = true
  blockCode : (blockProgram (base + 704#64)).CodeLoaded s.mem
  single : s.mem.read64 (base + 2344#64) = 1#64
  table : ∀ i : Fin 80, s.mem.read64 (base + 1640#64 + wordOffset i.val) = roundConstant i

structure BlocksSite (base : Word) (s t : Arm64.State) : Prop where
  path : LinkedPath s t
  live : t.status = .Running
  pc : t.pc = base + 704#64
  stack : t.sp = s.sp - 96#64
  context : t.readReg64 .x0 = s.readReg64 .x0
  data : t.readReg64 .x1 = s.readReg64 .x0 + 72#64
  count : t.readReg64 .x2 = base + 2344#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem borrow_replays {base s t input} (entry : BorrowEntry base s input)
    (site : BlocksSite base s t) : Subcall t 1#64 := by
  let stack := stackRegion s
  let ctx := stateRegion s
  let image := imageRegion base
  have ranges := blockGeometry entry.toBorrowGeometry (t.readReg64 .lr)
  have addr : addresses t = blockAddresses base s := by
    change Addresses.mk (t.readReg64 .x0) (t.readReg64 .x1) (t.readReg64 .x2) = _
    rw [site.context, site.data, site.count]
    rfl
  have savedStack : frame t = blockFrame s := by
    unfold frame blockFrame regionSlice stackRegion
    rw [site.stack, BitVec.sub_sub]
    simp
  have text : code t = blockText base := by
    unfold code blockText regionSlice imageRegion
    rw [site.pc]
  have table : constants t = blockTable base := by
    unfold constants blockTable regionSlice imageRegion
    rw [site.pc, BitVec.add_assoc]
    rfl
  obtain ⟨_, path⟩ := site.path
  have stackRead (off span : Nat) (fits : off + span ≤ 736) :
      t.mem.canRead (stack.base + BitVec.ofNat 64 off) span = true :=
    path.keepsReadable _ span (caller_region_read s.mem stack entry.stackValid entry.stackRead off span fits)
  have stackWrite (off span : Nat) (fits : off + span ≤ 736) :
      t.mem.canWrite (stack.base + BitVec.ofNat 64 off) span = true :=
    path.keepsWritable _ span (caller_region_write s.mem stack entry.stackValid entry.stackWrite off span fits)
  have stateRead (off span : Nat) (fits : off + span ≤ 200) :
      t.mem.canRead (ctx.base + BitVec.ofNat 64 off) span = true :=
    path.keepsReadable _ span (caller_region_read s.mem ctx entry.stateValid entry.stateRead off span fits)
  have stateWrite (off span : Nat) (fits : off + span ≤ 200) :
      t.mem.canWrite (ctx.base + BitVec.ofNat 64 off) span = true :=
    path.keepsWritable _ span (caller_region_write s.mem ctx entry.stateValid entry.stateWrite off span fits)
  have imageRead (off span : Nat) (fits : off + span ≤ 2352) :
      t.mem.canRead (base + BitVec.ofNat 64 off) span = true :=
    path.keepsReadable _ span (caller_region_read s.mem image entry.imageValid entry.imageRead off span fits)
  have imageValue (off : Nat) (fits : off + 8 ≤ 2352) :
      t.mem.read64 (base + BitVec.ofNat 64 off) = s.mem.read64 (base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside : image.Contains (base + BitVec.ofNat 64 (off + j.val)) :=
      caller_region_contains_offset image entry.imageValid _ (by change off + j.val < 2352; have := j.isLt; omega)
    exact path.frame_outside_exclusive entry.permissions _ (by
      rintro (ctxCell | digestCell | frameCell)
      · exact entry.stateImage _ ⟨ctxCell, inside⟩
      · exact entry.digestImage _ ⟨digestCell, inside⟩
      · exact entry.stackImage _ ⟨frameCell, inside⟩)
  refine ⟨?_, ?_, ?_, ?_, site.pc.symm ▸ path.keepsCode entry.blockCode, site.live⟩
  · rw [addr, savedStack, text, table]
    exact ranges
  · constructor
    · intro i
      rw [savedStack]
      change t.mem.canRead (stack.base + BitVec.ofNat 64 0 + wordOffset i.val) 8 = true
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact stackRead _ 8 (by have := i.isLt; omega)
    · intro i
      rw [savedStack]
      change t.mem.canWrite (stack.base + BitVec.ofNat 64 0 + wordOffset i.val) 8 = true
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact stackWrite _ 8 (by have := i.isLt; omega)
    · intro i
      rw [addr]
      exact stateRead (8 * i.val) 8 (by have := i.isLt; omega)
    · intro i
      rw [addr]
      exact stateWrite (8 * i.val) 8 (by have := i.isLt; omega)
    · intro j fit
      rw [addr]
      change t.mem.canRead (ctx.base + BitVec.ofNat 64 72 + BitVec.ofNat 64 j) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stateRead _ 8 (by change j + 8 ≤ 128 at fit; omega)
    · intro i
      rw [table]
      change t.mem.canRead (base + BitVec.ofNat 64 1640 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact imageRead _ 8 (by have := i.isLt; omega)
    · intro i
      rw [table]
      change t.mem.read64 (base + BitVec.ofNat 64 1640 + BitVec.ofNat 64 (8 * i.val)) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine (imageValue (1640 + 8 * i.val) (by have := i.isLt; omega)).trans ?_
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact entry.table i
    · intro i
      exact (snapshot_data _ _ i).symm
  · rw [site.count]
    exact imageRead 2344 8 (by decide)
  · unfold countValue
    rw [site.count]
    exact (imageValue 2344 (by decide)).trans entry.single

end Crypto.SHA512Final.ARM64

namespace Crypto.SHA512Final.ARM64

open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.SHA512Blocks.ARM64 (Subcall)
open Crypto.SHA512Blocks.ARM64.Caller (extraEntry extraEntry_effect extraEntry_replays)

set_option maxRecDepth 8192 in
theorem extra_borrow {base s input} (entry : BorrowEntry base s input)
    (source : TailLoaded s input) (long : 112 ≤ input.count.toNat % 128) :
    BlocksSite base s (extraEntry (selected s input)) ∧
      Subcall (extraEntry (selected s input)) 1#64 := by
  let chosen := selected s input
  let next := extraEntry chosen
  have selection := padding_replays entry.toOpeningEntry source
  have position := selection.pc.trans (congrArg ((base + 464#64) + ·)
    (if_neg (Nat.not_lt_of_ge long)))
  obtain ⟨_, native⟩ := extraEntry_replays position selection.live selection.text
  have effect := extraEntry_effect chosen position
  have pc : next.pc = base + 704#64 := by
    rw [show next.pc = _ from effect.target, BitVec.add_assoc]
    rfl
  have count : next.readReg64 .x2 = base + 2344#64 := by
    rw [show next.readReg64 .x2 = _ from effect.countPointer, BitVec.add_assoc]
    rfl
  have site : BlocksSite base s next :=
    ⟨selection.path.trans (LinkedPath.from native (by decide +kernel)),
      effect.status.trans selection.live, pc, effect.stack.trans selection.stack,
      effect.context.trans selection.state, effect.data.trans selection.buffer, count⟩
  exact ⟨site, borrow_replays entry site⟩

end Crypto.SHA512Final.ARM64
