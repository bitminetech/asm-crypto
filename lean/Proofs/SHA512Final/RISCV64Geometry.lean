import Proofs.SHA512Final.RISCV64Padding
import Proofs.SHA512Blocks.RISCV64OrdinaryFinalGeometry

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks (Addresses EntryMemory)
open Crypto.SHA512Blocks.RISCV64 (addresses frame code constants link)

def stackRegion (s : CPU) : Region := ⟨s.reg 2#5 - 864#64, 864⟩

def imageRegion (base : Addr) : Region := ⟨base, 2504⟩

structure Geometry (base : Addr) (s : CPU) (input : Input) : Prop
    extends PaddingEntry base s input where
  imageValid : (imageRegion base).Valid
  stackValid : (stackRegion s).Valid
  stateStack : (context s).Disjoint (stackRegion s)
  stateImage : (context s).Disjoint (imageRegion base)
  stackImage : (stackRegion s).Disjoint (imageRegion base)

structure BlocksSite (base : Addr) (s core : CPU) : Prop where
  pc : core.pc = base + 320#64
  stack : core.reg 2#5 = s.reg 2#5 - 112#64
  state : core.reg 10#5 = s.reg 10#5
  data : core.reg 11#5 = s.reg 10#5 + 72#64
  count : core.reg 12#5 = s.reg 2#5 - 112#64 + 104#64

private theorem countOffset (sp : Addr) :
    sp - 112#64 + 104#64 = sp - 864#64 + 856#64 := by bv_omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem block_geometry {base s input core} (entry : Geometry base s input) (site : BlocksSite base s core) :
    EntryMemory (addresses core) 1#64 (frame core) (code core) (constants core) (link core) := by
  let a := addresses core
  let ctx := context s
  let work := stackRegion s
  let image := imageRegion base
  have stateAt : a.hashRegion = regionSlice ctx 0 64 := by
    change (⟨core.reg 10#5, 64⟩ : Region) = ⟨s.reg 10#5 + 0#64, 64⟩
    rw [site.state, BitVec.add_zero]
  have dataAt : a.dataRegion 1#64 = regionSlice ctx 72 128 :=
    congrArg (fun p : Addr => Region.mk p 128) site.data
  have countAt : a.countRegion = regionSlice work 856 8 :=
    congrArg (fun p : Addr => Region.mk p 8) (site.count.trans (countOffset _))
  have textAt : code core = regionSlice image 320 1540 :=
    congrArg (fun p : Addr => Region.mk p 1540) site.pc
  have tableAt : constants core = regionSlice image 1864 640 := by
    unfold constants regionSlice
    rw [site.pc, BitVec.add_assoc]
    rfl
  have frameAt : frame core = regionSlice work 0 752 := by
    have shape := congrArg (fun p : Addr => Region.mk (p - 752#64) 752) site.stack
    refine shape.trans ?_
    change (⟨(s.reg 2#5 - 112#64) - 752#64, 752⟩ : Region) = ⟨work.base + 0#64, 752⟩
    rw [BitVec.sub_sub, BitVec.add_zero]
    rfl
  have linkValid : (link core).Valid := by
    change (core.reg 1#5).toNat + 0 ≤ 2^64
    exact (core.reg 1#5).isLt.le
  have ctxFit : 0 + 64 ≤ ctx.bytes := by change 0 + 64 ≤ 200; decide
  have dataFit : 72 + 128 ≤ ctx.bytes := by change 72 + 128 ≤ 200; decide
  have ctFit : 856 + 8 ≤ work.bytes := by change 856 + 8 ≤ 864; decide
  have frFit : 0 + 752 ≤ work.bytes := by change 0 + 752 ≤ 864; decide
  have txFit : 320 + 1540 ≤ image.bytes := by change 320 + 1540 ≤ 2504; decide
  have tbFit : 1864 + 640 ≤ image.bytes := by change 1864 + 640 ≤ 2504; decide
  have stateIn (p : Addr) (h : a.hashRegion.Contains p) : ctx.Contains p :=
    regionSlice_inside ctx 0 64 entry.contextValid ctxFit p (stateAt ▸ h)
  have frameIn (p : Addr) (h : (frame core).Contains p) : work.Contains p :=
    regionSlice_inside work 0 752 entry.stackValid frFit p (frameAt ▸ h)
  refine ⟨⟨?_, ?_, ?_⟩,
    stateAt.symm ▸ regionSlice_valid ctx 0 64 entry.contextValid ctxFit,
    countAt.symm ▸ regionSlice_valid work 856 8 entry.stackValid ctFit,
    dataAt.symm ▸ regionSlice_valid ctx 72 128 entry.contextValid dataFit,
    frameAt.symm ▸ regionSlice_valid work 0 752 entry.stackValid frFit,
    textAt.symm ▸ regionSlice_valid image 320 1540 entry.imageValid txFit,
    tableAt.symm ▸ regionSlice_valid image 1864 640 entry.imageValid tbFit, linkValid, ?_, ?_⟩
  · change (core.reg 10#5).toNat % 8 = 0
    rw [site.state]
    exact entry.contextAligned
  · change (core.reg 11#5).toNat % 8 = 0
    rw [site.data, BitVec.toNat_add]
    have := entry.contextAligned
    change ((s.reg 10#5).toNat + 72) % 2^64 % 8 = 0
    omega
  · change (core.reg 12#5).toNat % 8 = 0
    rw [site.count, BitVec.toNat_add, BitVec.toNat_sub]
    have := entry.stackAligned
    change ((2^64 - 112 + (s.reg 2#5).toNat) % 2^64 + 104) % 2^64 % 8 = 0
    omega
  · intro p ⟨h, f⟩
    exact entry.stateStack p ⟨stateIn p h, frameIn p f⟩
  · intro p read written
    have offImage (inside : image.Contains p) : False := by
      rcases written with st | stk
      · exact entry.stateImage p ⟨stateIn p st, inside⟩
      · exact entry.stackImage p ⟨frameIn p stk, inside⟩
    rcases read with bytes | ct | text | table | ret
    · have data : (regionSlice ctx 72 128).Contains p := dataAt ▸ bytes
      rcases written with st | stk
      · exact regionSlices_disjoint ctx 0 64 72 128 entry.contextValid (by decide) dataFit p ⟨stateAt ▸ st, data⟩
      · exact entry.stateStack p ⟨regionSlice_inside ctx 72 128 entry.contextValid dataFit p data, frameIn p stk⟩
    · have count : (regionSlice work 856 8).Contains p := countAt ▸ ct
      rcases written with st | stk
      · exact entry.stateStack p ⟨stateIn p st, regionSlice_inside work 856 8 entry.stackValid ctFit p count⟩
      · exact regionSlices_disjoint work 0 752 856 8 entry.stackValid (by decide) ctFit p ⟨frameAt ▸ stk, count⟩
    · exact offImage (regionSlice_inside image 320 1540 entry.imageValid txFit p (textAt ▸ text))
    · exact offImage (regionSlice_inside image 1864 640 entry.imageValid tbFit p (tableAt ▸ table))
    · exact (Nat.not_lt_of_ge ret.1) ret.2

end Crypto.SHA512Final.RISCV64
