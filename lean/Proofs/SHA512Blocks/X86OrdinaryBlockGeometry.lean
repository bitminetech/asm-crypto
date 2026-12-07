import Proofs.SHA512Blocks.X86OrdinaryBlockDispatch

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.SHA512Block.X86_64 (hashAddress)
open Crypto.Poly1305.X86_64 (callerStack)

private theorem addAligned {p : Val} {n : Nat} (a : p.toNat % 8 = 0) (b : n % 8 = 0) :
    (p + BitVec.ofNat 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem logicalCountSize {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    (blockCount (updateEntry s)).toNat = m.bytes.size / 128 := by
  have front := ordinaryUpdateGate call
  rw [front.count, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.memory.countFits,
    Nat.shiftRight_eq_div_pow]

set_option maxRecDepth 8192 in
theorem ordinaryBlockGeometryScoped {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (present : blockCount (updateEntry s) ≠ 0#64) :
    let core := compressorEntry (updateEntry s)
    EntryMemory (addresses core) (blockCount (updateEntry s)) (frame core) (code core) (constants core) (link core) ∧
      ∀ p, (scope (addresses core) (blockCount (updateEntry s)) (frame core) (code core) (constants core)
        (link core)).protected p → (callScope base s extent).protected p := by
  let core := compressorEntry (updateEntry s)
  let c := callMemory base s extent
  let stack := c.frame
  let input := c.input
  let image := c.image
  let n := blockCount (updateEntry s)
  let a := addresses core
  have mem := call.memory
  have native := ordinaryBlockDispatch call present
  have hash : a.hashRegion = regionSlice stack 768 64 := by
    unfold a Addresses.hashRegion addresses hashAddress regionSlice
    rw [show core.regs.get .rdi = _ from native.context]
    exact congrArg (fun p : Val => Region.mk p 64) (callerFrameAddress s 264 (by decide))
  have value : a.countRegion = regionSlice stack 704 8 := by
    unfold a Addresses.countRegion addresses regionSlice
    rw [show core.regs.get .rdx = _ from native.countPointer]
    exact congrArg (fun p : Val => Region.mk p 8) (callerFrameAddress s 328 (by decide))
  have data : a.dataRegion n = regionSlice input m.offset (128 * n.toNat) := by
    unfold a Addresses.dataRegion addresses regionSlice
    rw [show core.regs.get .rsi = _ from native.payload]
    rfl
  have codeShape : code core = regionSlice image 784 1135 := by
    unfold code regionSlice
    rw [show core.rip = _ from native.pc]
    rfl
  have tableShape : constants core = regionSlice image 1920 640 := by
    unfold constants regionSlice
    rw [show core.rip = _ from native.pc, BitVec.add_assoc]
    rfl
  have frameShape : frame core = regionSlice stack 0 696 := by
    unfold frame callerStack regionSlice
    rw [show core.regs.get .rsp = _ from native.stack, BitVec.sub_sub, BitVec.sub_sub]
    change (⟨s.regs.get .rsp - 1032#64, 696⟩ : Region) = ⟨stack.base + 0#64, 696⟩
    rw [BitVec.add_zero]
    rfl
  have linkShape : link core = regionSlice stack 696 8 := by
    unfold link regionSlice
    rw [show core.regs.get .rsp = _ from native.stack]
    exact congrArg (fun p : Val => Region.mk p 8) (callerFrameAddress s 336 (by decide))
  have fit : m.offset + 128 * n.toNat ≤ input.bytes := by
    rw [show n.toNat = _ from logicalCountSize call]
    have ext : m.offset + m.bytes.size ≤ extent := mem.usedExtent
    have chunks := Nat.div_mul_le_self m.bytes.size 128
    rw [Nat.mul_comm] at chunks
    change _ ≤ extent
    omega
  have aligned : stack.base.toNat % 8 = 0 := by
    change ((s.regs.get .rsp - 1032#64).toNat % 8) = 0
    rw [BitVec.toNat_sub]
    have := call.stackAlignment
    change (2^64 - 1032 + (s.regs.get .rsp).toNat) % 2^64 % 8 = 0
    omega
  have hashShape : a.hash = stack.base + BitVec.ofNat 64 768 := congrArg Region.base hash
  have valueShape : a.count = stack.base + BitVec.ofNat 64 704 := congrArg Region.base value
  have dataShape : a.data = input.base + BitVec.ofNat 64 m.offset := congrArg Region.base data
  have frameFits : 0 + 696 ≤ stack.bytes := by change 0 + 696 ≤ 1032; decide
  have hashFits : 768 + 64 ≤ stack.bytes := by change 768 + 64 ≤ 1032; decide
  have countFits : 704 + 8 ≤ stack.bytes := by change 704 + 8 ≤ 1032; decide
  have linkFits : 696 + 8 ≤ stack.bytes := by change 696 + 8 ≤ 1032; decide
  have codeFits : 784 + 1135 ≤ image.bytes := by change 784 + 1135 ≤ 2624; decide
  have tableFits : 1920 + 640 ≤ image.bytes := by change 1920 + 640 ≤ 2624; decide
  constructor
  swap
  · intro p admitted
    change (_ ∨ _ ∨ _ ∨ _ ∨ _) ∨ (_ ∨ _) at admitted
    rcases admitted with (payload | count | text | table | ret) | (digest | privateFrame)
    · exact .inl (.inl (.inl (regionSlice_inside input _ _ mem.inputValid fit p (data ▸ payload))))
    · exact .inr (.inr (regionSlice_inside stack 704 8 mem.frameValid countFits p (value ▸ count)))
    · exact .inl (.inl (.inr (regionSlice_inside image 784 1135 mem.imageValid codeFits p (codeShape ▸ text))))
    · exact .inl (.inl (.inr (regionSlice_inside image 1920 640 mem.imageValid tableFits p (tableShape ▸ table))))
    · exact .inr (.inr (regionSlice_inside stack 696 8 mem.frameValid linkFits p (linkShape ▸ ret)))
    · exact .inr (.inr (regionSlice_inside stack 768 64 mem.frameValid hashFits p (hash ▸ digest)))
    · exact .inr (.inr (regionSlice_inside stack 0 696 mem.frameValid frameFits p (frameShape ▸ privateFrame)))
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hashShape]; exact addAligned aligned (by decide)
  · rw [dataShape]; exact addAligned mem.inputAligned mem.layout.2.1
  · rw [valueShape]; exact addAligned aligned (by decide)
  · rw [hash]; exact regionSlice_valid _ _ _ mem.frameValid hashFits
  · rw [value]; exact regionSlice_valid _ _ _ mem.frameValid countFits
  · rw [data]; exact regionSlice_valid _ _ _ mem.inputValid fit
  · rw [frameShape]; exact regionSlice_valid _ _ _ mem.frameValid frameFits
  · rw [codeShape]; exact regionSlice_valid _ _ _ mem.imageValid codeFits
  · rw [tableShape]; exact regionSlice_valid _ _ _ mem.imageValid tableFits
  · rw [linkShape]; exact regionSlice_valid _ _ _ mem.frameValid linkFits
  · rw [hash, frameShape]
    intro p both
    exact regionSlices_disjoint stack 0 696 768 64 mem.frameValid (by decide) hashFits p ⟨both.2, both.1⟩
  · intro p read written
    have outer : stack.Contains p := by
      rcases written with h | f
      · exact regionSlice_inside stack 768 64 mem.frameValid hashFits p (hash ▸ h)
      · exact regionSlice_inside stack 0 696 mem.frameValid frameFits p (frameShape ▸ f)
    rcases read with payload | countPtr | text | table | ret
    · exact mem.frameInput p ⟨outer, regionSlice_inside input _ _ mem.inputValid fit p (data ▸ payload)⟩
    · rcases written with h | f
      · exact regionSlices_disjoint stack 704 8 768 64 mem.frameValid (by decide) hashFits p ⟨value ▸ countPtr, hash ▸ h⟩
      · exact regionSlices_disjoint stack 0 696 704 8 mem.frameValid (by decide) countFits p ⟨frameShape ▸ f, value ▸ countPtr⟩
    · exact mem.frameImage p ⟨outer, regionSlice_inside image 784 1135 mem.imageValid codeFits p (codeShape ▸ text)⟩
    · exact mem.frameImage p ⟨outer, regionSlice_inside image 1920 640 mem.imageValid tableFits p (tableShape ▸ table)⟩
    · rcases written with h | f
      · exact regionSlices_disjoint stack 696 8 768 64 mem.frameValid (by decide) hashFits p ⟨linkShape ▸ ret, hash ▸ h⟩
      · exact regionSlices_disjoint stack 0 696 696 8 mem.frameValid (by decide) linkFits p ⟨frameShape ▸ f, linkShape ▸ ret⟩

theorem ordinaryBlockGeometry {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (present : blockCount (updateEntry s) ≠ 0#64) :
    let core := compressorEntry (updateEntry s)
    EntryMemory (addresses core) (blockCount (updateEntry s)) (frame core) (code core) (constants core) (link core) :=
  (ordinaryBlockGeometryScoped call present).1

end Crypto.SHA512Blocks.X86_64.Caller
