import Proofs.SHA512Final.X86Selection
import Proofs.SHA512Blocks.X86OrdinaryFinalGeometry

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks (Addresses EntryMemory)
open Crypto.SHA512Blocks.X86_64 (addresses frame code constants link)
open Crypto.Poly1305.X86_64 (callerStack)

def blockImage (base : Val) : Region := ⟨base, 2064⟩

structure Geometry (base : Val) (authority : Authority) (s : Cpu) (input : Input) : Prop
    extends Entry base authority s input where
  imageValid : (blockImage base).Valid
  stateImage : (context s).Disjoint (blockImage base)
  frameImage : (stack s).Disjoint (blockImage base)
  stateStack : (context s).Disjoint (stack s)
  stateAlign : (s.regs.get .rdi).toNat % 8 = 0
  stackAlign : (s.regs.get .rsp).toNat % 8 = 0

structure BlocksSite (base : Val) (s core : Cpu) : Prop where
  pc : core.rip = base + 288#64
  stack : core.regs.get .rsp = s.regs.get .rsp - 64#64
  state : core.regs.get .rdi = s.regs.get .rdi
  data : core.regs.get .rsi = s.regs.get .rdi + 72#64
  count : core.regs.get .rdx = s.regs.get .rsp - 56#64

private theorem subtractStack (p : Val) : p - 56#64 = p - 760#64 + 704#64 := by bv_omega
private theorem subtractLink (p : Val) : p - 64#64 = p - 760#64 + 696#64 := by bv_omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem block_geometry {base authority s input core} (entry : Geometry base authority s input)
    (site : BlocksSite base s core) :
    EntryMemory (addresses core) 1#64 (frame core) (code core) (constants core) (link core) := by
  let a := addresses core
  let ctx := context s
  let work := stack s
  let img := blockImage base
  have stateAt : a.hashRegion = regionSlice ctx 0 64 := by
    change (⟨core.regs.get .rdi, 64⟩ : Region) = ⟨s.regs.get .rdi + 0#64, 64⟩
    rw [site.state, BitVec.add_zero]
  have dataAt : a.dataRegion 1#64 = regionSlice ctx 72 128 :=
    congrArg (fun p : Val => Region.mk p 128) site.data
  have countAt : a.countRegion = regionSlice work 704 8 :=
    congrArg (fun p : Val => Region.mk p 8) (site.count.trans (subtractStack _))
  have textAt : code core = regionSlice img 288 1135 :=
    congrArg (fun p : Val => Region.mk p 1135) site.pc
  have tableAt : constants core = regionSlice img 1424 640 := by
    unfold constants regionSlice
    rw [site.pc, BitVec.add_assoc]
    rfl
  have frameAt : frame core = regionSlice work 0 696 := by
    unfold frame callerStack regionSlice
    rw [site.stack, BitVec.sub_sub, BitVec.sub_sub]
    change (⟨s.regs.get .rsp - 760#64, 696⟩ : Region) = ⟨work.base + 0#64, 696⟩
    rw [BitVec.add_zero]
    rfl
  have linkAt : link core = regionSlice work 696 8 :=
    congrArg (fun p : Val => Region.mk p 8) (site.stack.trans (subtractLink _))
  have ctxFit : 0 + 64 ≤ ctx.bytes := by change 0 + 64 ≤ 200; decide
  have dataFit : 72 + 128 ≤ ctx.bytes := by change 72 + 128 ≤ 200; decide
  have ctFit : 704 + 8 ≤ work.bytes := by change 704 + 8 ≤ 760; decide
  have frFit : 0 + 696 ≤ work.bytes := by change 0 + 696 ≤ 760; decide
  have lkFit : 696 + 8 ≤ work.bytes := by change 696 + 8 ≤ 760; decide
  have txFit : 288 + 1135 ≤ img.bytes := by change 288 + 1135 ≤ 2064; decide
  have tbFit : 1424 + 640 ≤ img.bytes := by change 1424 + 640 ≤ 2064; decide
  have stateIn (p : Val) (h : a.hashRegion.Contains p) : ctx.Contains p :=
    regionSlice_inside ctx 0 64 entry.contextValid ctxFit p (stateAt ▸ h)
  have frameIn (p : Val) (h : (frame core).Contains p) : work.Contains p :=
    regionSlice_inside work 0 696 entry.stackValid frFit p (frameAt ▸ h)
  refine ⟨⟨?_, ?_, ?_⟩,
    stateAt.symm ▸ regionSlice_valid ctx 0 64 entry.contextValid ctxFit,
    countAt.symm ▸ regionSlice_valid work 704 8 entry.stackValid ctFit,
    dataAt.symm ▸ regionSlice_valid ctx 72 128 entry.contextValid dataFit,
    frameAt.symm ▸ regionSlice_valid work 0 696 entry.stackValid frFit,
    textAt.symm ▸ regionSlice_valid img 288 1135 entry.imageValid txFit,
    tableAt.symm ▸ regionSlice_valid img 1424 640 entry.imageValid tbFit,
    linkAt.symm ▸ regionSlice_valid work 696 8 entry.stackValid lkFit, ?_, ?_⟩
  · change (core.regs.get .rdi).toNat % 8 = 0
    rw [site.state]
    exact entry.stateAlign
  · change (core.regs.get .rsi).toNat % 8 = 0
    rw [site.data, BitVec.toNat_add]
    have := entry.stateAlign
    change ((s.regs.get .rdi).toNat + 72) % 2^64 % 8 = 0
    omega
  · change (core.regs.get .rdx).toNat % 8 = 0
    rw [site.count, BitVec.toNat_sub]
    have := entry.stackAlign
    change (2^64 - 56 + (s.regs.get .rsp).toNat) % 2^64 % 8 = 0
    omega
  · intro p ⟨h, f⟩
    exact entry.stateStack p ⟨stateIn p h, frameIn p f⟩
  · intro p read written
    have offImage (inside : img.Contains p) : False := by
      rcases written with st | stk
      · exact entry.stateImage p ⟨stateIn p st, inside⟩
      · exact entry.frameImage p ⟨frameIn p stk, inside⟩
    have offStack (o n : Nat) (after : 696 ≤ o) (fit : o + n ≤ work.bytes)
        (inside : (regionSlice work o n).Contains p) : False := by
      rcases written with st | stk
      · exact entry.stateStack p ⟨stateIn p st, regionSlice_inside work o n entry.stackValid fit p inside⟩
      · exact regionSlices_disjoint work 0 696 o n entry.stackValid (by omega) fit p ⟨frameAt ▸ stk, inside⟩
    rcases read with bytes | ct | text | table | ret
    · have data : (regionSlice ctx 72 128).Contains p := dataAt ▸ bytes
      rcases written with st | stk
      · exact regionSlices_disjoint ctx 0 64 72 128 entry.contextValid (by decide) dataFit p ⟨stateAt ▸ st, data⟩
      · exact entry.stateStack p ⟨regionSlice_inside ctx 72 128 entry.contextValid dataFit p data, frameIn p stk⟩
    · exact offStack 704 8 (by decide) ctFit (countAt ▸ ct)
    · exact offImage (regionSlice_inside img 288 1135 entry.imageValid txFit p (textAt ▸ text))
    · exact offImage (regionSlice_inside img 1424 640 entry.imageValid tbFit p (tableAt ▸ table))
    · exact offStack 696 8 (by decide) lkFit (linkAt ▸ ret)

end Crypto.SHA512Final.X86_64
