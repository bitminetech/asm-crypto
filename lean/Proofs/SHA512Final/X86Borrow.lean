import Proofs.SHA512Final.X86Dispatch
import Proofs.SHA512Blocks.X86OrdinaryFinalSubcall

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Final (Input)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Blocks.X86_64 (addresses constants code frame link owned snapshot Subcall)
open Crypto.SHA512Blocks (read64_bytes)
open Crypto.SHA512Blocks.X86_64.Caller (digestCore digestCallOffset pathKeepsByte callReadOnly)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView_read64 byteView_read)
open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (toLE)

structure BorrowEntry (base : Val) (authority : Authority) (s : Cpu) (input : Input) : Prop
    extends Geometry base authority s input where
  canonicalContext : ∀ p, (context s).Contains p → canonical p = true
  canonicalStack : ∀ p, (stack s).Contains p → canonical p = true
  canonicalImage : ∀ p, (blockImage base).Contains p → canonical p = true
  stackABI : (s.regs.get .rsp + 8#64).toNat % 16 = 0
  stackAvailable : 760 ≤ (s.regs.get .rsp).toNat
  imageImmutable : ∀ p, (blockImage base).Contains p → ¬authority.writable p
  blocks : Crypto.X86_64.FieldReplay.loaded Crypto.SHA512Block.X86_64.blockImage (base + 288#64) s
  table : ∀ i : Fin 80, s.mem.readSize .q (base + 1424#64 + wordOffset i.val) = roundConstant i

private theorem canonicalBlocks {base a s input core} (entry : BorrowEntry base a s input)
    (site : BlocksSite base s core) (p : Val) (inside : (owned core (snapshot core 1#64)).protected p) :
    canonical p = true := by
  let c := context s
  let w := stack s
  let image := blockImage base
  have stateAt : (addresses core).hashRegion = regionSlice c 0 64 := by
    change (⟨core.regs.get .rdi, 64⟩ : Region) = ⟨s.regs.get .rdi + 0#64, 64⟩
    rw [site.state, BitVec.add_zero]
  have dataAt : (addresses core).dataRegion 1#64 = regionSlice c 72 128 :=
    congrArg (fun p : Val => Region.mk p 128) site.data
  have wCount (u : Val) : u - 56#64 = u - 760#64 + 704#64 := by bv_omega
  have countAt : (addresses core).countRegion = regionSlice w 704 8 :=
    congrArg (fun p : Val => Region.mk p 8) (site.count.trans (wCount _))
  have textAt : code core = regionSlice image 288 1135 :=
    congrArg (fun p : Val => Region.mk p 1135) site.pc
  have tableAt : constants core = regionSlice image 1424 640 := by
    unfold constants regionSlice
    rw [site.pc, BitVec.add_assoc]
    rfl
  have frameAt : frame core = regionSlice w 0 696 := by
    unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
    rw [site.stack, BitVec.sub_sub, BitVec.sub_sub]
    change (⟨s.regs.get .rsp - 760#64, 696⟩ : Region) = ⟨w.base + 0#64, 696⟩
    rw [BitVec.add_zero]
    rfl
  have wLink (u : Val) : u - 64#64 = u - 760#64 + 696#64 := by bv_omega
  have linkAt : link core = regionSlice w 696 8 :=
    congrArg (fun p : Val => Region.mk p 8) (site.stack.trans (wLink _))
  change (_ ∨ _ ∨ _ ∨ _ ∨ _) ∨ (_ ∨ _) at inside
  rcases inside with (data | count | text | table | saved) | (state | frame)
  · exact entry.canonicalContext p (regionSlice_inside c 72 128 entry.contextValid
      (by change 72 + 128 ≤ 200; decide) p (dataAt ▸ data))
  · exact entry.canonicalStack p (regionSlice_inside w 704 8 entry.stackValid
      (by change 704 + 8 ≤ 760; decide) p (countAt ▸ count))
  · exact entry.canonicalImage p (regionSlice_inside image 288 1135 entry.imageValid
      (by change 288 + 1135 ≤ 2064; decide) p (textAt ▸ text))
  · exact entry.canonicalImage p (regionSlice_inside image 1424 640 entry.imageValid
      (by change 1424 + 640 ≤ 2064; decide) p (tableAt ▸ table))
  · exact entry.canonicalStack p (regionSlice_inside w 696 8 entry.stackValid
      (by change 696 + 8 ≤ 760; decide) p (linkAt ▸ saved))
  · exact entry.canonicalContext p (regionSlice_inside c 0 64 entry.contextValid
      (by change 0 + 64 ≤ 200; decide) p (stateAt ▸ state))
  · exact entry.canonicalStack p (regionSlice_inside w 0 696 entry.stackValid
      (by change 0 + 696 ≤ 760; decide) p (frameAt ▸ frame))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem borrow_compression {base a s input stage extra} (entry : BorrowEntry base a s input)
    (prepared : FinalDigestDispatch base a s stage extra)
    (stageImage : ∀ p, (blockImage base).Contains p → stage.mem.read p = s.mem.read p) :
    Subcall (digestCore extra stage) 1#64 := by
  let core := digestCore extra stage
  let count : Val := 1#64
  let image := blockImage base
  have geo := block_geometry entry.toGeometry prepared.geometry
  have canonicalCore (p : Val) (inside : (owned core (snapshot core count)).protected p) : canonical p = true :=
    canonicalBlocks entry prepared.geometry p inside
  have imageByte (p : Val) (inImage : image.Contains p) : core.mem.read p = s.mem.read p := by
    have away := entry.imageImmutable p inImage
    exact (callReadOnly prepared.call p away).trans
      ((pathKeepsByte ((MachineSeedPath.fragment prepared.buffers).trans
        (MachineSeedPath.fragment prepared.countArgs)) p away).trans (stageImage p inImage))
  have text : Crypto.X86_64.FieldReplay.loaded Crypto.SHA512Block.X86_64.blockImage core.rip core := by
    rw [show core.rip = _ from prepared.geometry.pc]
    intro i fit
    have width : Crypto.Keccak256.byteLength Crypto.SHA512Block.X86_64.blockImage = 1135 := by decide +kernel
    have bound := fit
    rw [width] at bound
    have inImage : image.Contains (base + 288#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 288 = 288#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset image entry.imageValid _ (by change 288 + i < 2064; omega)
    exact (congrArg UInt8.ofBitVec (imageByte _ inImage)).trans (entry.blocks i fit)
  have table (i : Fin 80) :
      core.mem.readSize .q ((constants core).base + wordOffset i.val) = roundConstant i := by
    have tablePC : (constants core).base = base + 1424#64 := by
      change core.rip + 1136#64 = _
      rw [show core.rip = _ from prepared.geometry.pc, BitVec.add_assoc]
      rfl
    rw [tablePC, ← entry.table i, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    simp only [wordOffset, BitVec.add_assoc]
    rw [← BitVec.ofNat_add, ← show BitVec.ofNat 64 1424 = 1424#64 from rfl, ← BitVec.ofNat_add]
    have inImage := caller_region_contains_offset image entry.imageValid (1424 + (8 * i.val + j.val))
      (by change 1424 + (8 * i.val + j.val) < 2064; have := i.isLt; have := j.isLt; omega)
    exact congrArg (fun b => some (none, b)) (imageByte _ inImage)
  refine ⟨⟨geo, fun p inCode => canonicalCore p (.inl (.inr (.inr (.inl inCode)))), ?_, ?_,
    prepared.live, ?_, ?_, table⟩, text, canonicalCore⟩
  · rw [show core.regs.get .rsp = _ from prepared.geometry.stack, BitVec.toNat_add, BitVec.toNat_sub]
    have align := entry.stackABI
    rw [BitVec.toNat_add] at align
    change ((s.regs.get .rsp).toNat + 8) % 2^64 % 16 = 0 at align
    change (((2^64 - 64 + (s.regs.get .rsp).toNat) % 2^64 + 8) % 2^64) % 16 = 0
    omega
  · rw [show core.regs.get .rsp = _ from prepared.geometry.stack, BitVec.toNat_sub]
    have available := entry.stackAvailable
    have bounded := (s.regs.get .rsp).isLt
    change 696 ≤ (2^64 - 64 + (s.regs.get .rsp).toNat) % 2^64
    omega
  · rw [prepared.ret]
    have fit : digestCallOffset extra ≤ 163 := by cases extra <;> decide
    exact entry.canonicalImage _ (caller_region_contains_offset image entry.imageValid _
      (by change digestCallOffset extra + 5 < 2064; omega))
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      change core.mem.read ((addresses core).hash + BitVec.ofNat 64 i.val) =
        (readBytes (Crypto.X86_64.byteView core.mem) (addresses core).hash 64)[i.val].toBitVec
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
    · intro i
      change core.mem.read ((addresses core).data + BitVec.ofNat 64 i.val) =
        (readBytes (Crypto.X86_64.byteView core.mem) (addresses core).data 128)[i.val].toBitVec
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
    · intro i
      have value : (Crypto.X86_64.byteView core.mem).read64 (addresses core).count = count := by
        rw [← byteView_read64]
        exact prepared.count
      have bytes := read64_bytes (Crypto.X86_64.byteView core.mem) (addresses core).count
      rw [value] at bytes
      change core.mem.read ((addresses core).count + BitVec.ofNat 64 i.val) = (toLE 8 count.toNat)[i.val].toBitVec
      rw [bytes]
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]

end Crypto.SHA512Final.X86_64
