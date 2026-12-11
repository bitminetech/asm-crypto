import Proofs.SHA512Update.ARM64CallSites

namespace Crypto.SHA512Update.ARM64

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.SHA512Blocks (Addresses)
open Crypto.SHA512Blocks.ARM64 (EntryRanges Subcall addresses frame constants link countValue snapshot_data)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def contextRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x19, 200⟩
def frameRegion (s : Arm64.State) : Region := ⟨s.sp - 640#64, 640⟩
def codeRegion (base : Word) : Region := ⟨base, 2192⟩

structure BufferGrants (base : Word) (s : Arm64.State) : Prop where
  validContext : (contextRegion s).Valid
  validFrame : (frameRegion s).Valid
  validCode : (codeRegion base).Valid
  separateContext : (contextRegion s).Disjoint (codeRegion base)
  separateStack : (frameRegion s).Disjoint (codeRegion base)
  separateFrame : (contextRegion s).Disjoint (frameRegion s)
  contextRead : ∀ p, (contextRegion s).Contains p → s.mem.canRead p 1 = true
  contextWrite : ∀ p, (contextRegion s).Contains p → s.mem.canWrite p 1 = true
  frameRead : ∀ p, (frameRegion s).Contains p → s.mem.canRead p 1 = true
  frameWrite : ∀ p, (frameRegion s).Contains p → s.mem.canWrite p 1 = true
  codeRead : ∀ p, (codeRegion base).Contains p → s.mem.canRead p 1 = true
  blockCode : (blockProgram (base + 544#64)).CodeLoaded s.mem
  single : s.mem.read64 (base + 2184#64) = 1#64
  table : ∀ i : Fin 80, s.mem.read64 (base + 1480#64 + wordOffset i.val) = roundConstant i

def bufferAddresses (base : Word) (s : Arm64.State) : Addresses :=
  ⟨s.readReg64 .x19, s.readReg64 .x19 + 72#64, base + 2184#64⟩

theorem bufferGeometry {base s} (g : BufferGrants base s) (ret : Word) :
    EntryRanges (bufferAddresses base s) 1#64 (frameRegion s)
      (regionSlice (codeRegion base) 544 932) (regionSlice (codeRegion base) 1480 640) ⟨ret, 0⟩ := by
  let a := bufferAddresses base s
  let ctx := contextRegion s
  let image := codeRegion base
  have hash : a.hashRegion = regionSlice ctx 0 64 := by
    simp [a, ctx, Addresses.hashRegion, bufferAddresses, contextRegion, regionSlice]
  have data : a.dataRegion 1#64 = regionSlice ctx 72 128 := rfl
  have pointer : a.countRegion = regionSlice image 2184 8 := rfl
  have hashFits : 0 + 64 ≤ ctx.bytes := by change 0 + 64 ≤ 200; decide
  have dataFits : 72 + 128 ≤ ctx.bytes := by change 72 + 128 ≤ 200; decide
  have countFits : 2184 + 8 ≤ image.bytes := by change 2184 + 8 ≤ 2192; decide
  have textFits : 544 + 932 ≤ image.bytes := by change 544 + 932 ≤ 2192; decide
  have tableFits : 1480 + 640 ≤ image.bytes := by change 1480 + 640 ≤ 2192; decide
  have hashInside (p : Word) (h : a.hashRegion.Contains p) : ctx.Contains p :=
    regionSlice_inside ctx 0 64 g.validContext hashFits p (hash ▸ h)
  refine ⟨?_, ?_, ?_, g.validFrame, ?_, ?_, Nat.le_of_lt ret.isLt, ?_, ?_⟩
  · rw [hash]
    exact regionSlice_valid ctx 0 64 g.validContext hashFits
  · rw [pointer]
    exact regionSlice_valid image 2184 8 g.validCode countFits
  · rw [data]
    exact regionSlice_valid ctx 72 128 g.validContext dataFits
  · exact regionSlice_valid image 544 932 g.validCode textFits
  · exact regionSlice_valid image 1480 640 g.validCode tableFits
  · intro p ⟨h, f⟩
    exact g.separateFrame p ⟨hashInside p h, f⟩
  · intro p shared exclusive
    have noImage (h : image.Contains p) : False := by
      rcases exclusive with hsh | frm
      · exact g.separateContext p ⟨hashInside p hsh, h⟩
      · exact g.separateStack p ⟨frm, h⟩
    rcases shared with bytes | ptr | text | table | once
    · have inside : (regionSlice ctx 72 128).Contains p := data ▸ bytes
      rcases exclusive with hsh | frm
      · exact regionSlices_disjoint ctx 0 64 72 128 g.validContext (by decide) dataFits p ⟨hash ▸ hsh, inside⟩
      · exact g.separateFrame p ⟨regionSlice_inside ctx 72 128 g.validContext dataFits p inside, frm⟩
    · exact noImage (regionSlice_inside image 2184 8 g.validCode countFits p (pointer ▸ ptr))
    · exact noImage (regionSlice_inside image 544 932 g.validCode textFits p text)
    · exact noImage (regionSlice_inside image 1480 640 g.validCode tableFits p table)
    · exact (Nat.not_lt_of_ge once.1) once.2

theorem BufferSite.subcall (site : BufferSite) {base s}
    (g : BufferGrants base s) (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (alive : s.status = .Running) : Subcall (site.enter s) 1#64 := by
  let t := site.enter s
  let ctx := contextRegion s
  let stk := frameRegion s
  let image := codeRegion base
  have outcome := site.enter_effect s pc
  have addr : addresses t = bufferAddresses base s := by
    change Addresses.mk (t.readReg64 .x0) (t.readReg64 .x1) (t.readReg64 .x2) = _
    rw [show t.readReg64 .x0 = _ from outcome.context, show t.readReg64 .x1 = _ from outcome.data,
      show t.readReg64 .x2 = _ from outcome.count]
    rfl
  have fm : frame t = stk := by unfold frame stk frameRegion; rw [show t.sp = _ from outcome.stack]
  have txt : Crypto.SHA512Blocks.ARM64.code t = regionSlice image 544 932 := by unfold Crypto.SHA512Blocks.ARM64.code image codeRegion regionSlice; rw [show t.pc = _ from outcome.target]
  have tbl : constants t = regionSlice image 1480 640 := by
    unfold constants image codeRegion regionSlice
    rw [show t.pc = _ from outcome.target, BitVec.add_assoc]
    rfl
  have mem : t.mem = s.mem := outcome.memory
  refine ⟨?_, ?_, ?_, ?_, ?_, outcome.status.trans alive⟩
  · rw [addr, fm, txt, tbl]
    exact bufferGeometry g _
  · constructor
    · intro i
      rw [mem, fm]
      exact caller_region_read s.mem stk g.validFrame g.frameRead (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 640; have := i.isLt; omega)
    · intro i
      rw [mem, fm]
      exact caller_region_write s.mem stk g.validFrame g.frameWrite (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 640; have := i.isLt; omega)
    · intro i
      rw [mem, addr]
      exact caller_region_read s.mem ctx g.validContext g.contextRead (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 200; have := i.isLt; omega)
    · intro i
      rw [mem, addr]
      exact caller_region_write s.mem ctx g.validContext g.contextWrite (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 200; have := i.isLt; omega)
    · intro j inside
      rw [mem, addr]
      change s.mem.canRead (ctx.base + BitVec.ofNat 64 72 + BitVec.ofNat 64 j) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_read s.mem ctx g.validContext g.contextRead (72 + j) 8 (by change 72 + j + 8 ≤ 200; change j + 8 ≤ 128 at inside; omega)
    · intro i
      rw [mem, tbl]
      change s.mem.canRead (image.base + BitVec.ofNat 64 1480 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_read s.mem image g.validCode g.codeRead (1480 + 8 * i.val) 8 (by change 1480 + 8 * i.val + 8 ≤ 2192; have := i.isLt; omega)
    · intro i
      rw [mem, tbl]
      exact g.table i
    · intro i
      exact (snapshot_data _ _ i).symm
  · rw [mem, show t.readReg64 .x2 = _ from outcome.count]
    exact caller_region_read s.mem image g.validCode g.codeRead 2184 8 (by change 2184 + 8 ≤ 2192; decide)
  · unfold countValue
    rw [mem, show t.readReg64 .x2 = _ from outcome.count]
    exact g.single
  · rw [show t.pc = _ from outcome.target, mem]
    exact g.blockCode

end Crypto.SHA512Update.ARM64
