import Proofs.Ed25519PublicKey.RISCV64ReboundSeedLayout
import Proofs.Ed25519PublicKey.RISCV64ReboundSeedAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside
  regionSlices_disjoint disjoint_subsets stackRegion_valid stackRegion_aligned)
open Crypto.SHA512Blocks.RISCV64.Caller
  (CallerEntry LinkedImage callMemory instructionSections)
open Crypto.SHA512Blocks.RISCV64.Caller.Seed (descriptor)

private theorem seedDescriptor_valid (seed : Vector UInt8 32) :
    (descriptor seed).WellFormed ∧ (descriptor seed).size < 2 ^ 64 ∧
      (descriptor seed).size ≤ 56 := by
  unfold descriptor Crypto.Reference.ByteList.WellFormed
  simp

structure RootSeedRegions (s : CPU) (authority : Authority) : Prop where
  stackValid : (stackRegion (s.reg 2#5) 1664).Valid
  inputValid : (regionSlice (stackRegion (s.reg 2#5) 1664) 1184 56).Valid
  digestValid : (regionSlice (stackRegion (s.reg 2#5) 1664) 1360 64).Valid
  frameValid : (regionSlice (stackRegion (s.reg 2#5) 1664) 0 1184).Valid
  imageValid : (reboundRVImage s).Valid
  inputAligned : (regionSlice (stackRegion (s.reg 2#5) 1664) 1184 56).base.toNat % 8 = 0
  digestAligned : (regionSlice (stackRegion (s.reg 2#5) 1664) 1360 64).base.toNat % 8 = 0
  digestInput : (regionSlice (stackRegion (s.reg 2#5) 1664) 1360 64).Disjoint
    (regionSlice (stackRegion (s.reg 2#5) 1664) 1184 56)
  digestFrame : (regionSlice (stackRegion (s.reg 2#5) 1664) 1360 64).Disjoint
    (regionSlice (stackRegion (s.reg 2#5) 1664) 0 1184)
  digestImage : (regionSlice (stackRegion (s.reg 2#5) 1664) 1360 64).Disjoint (reboundRVImage s)
  frameInput : (regionSlice (stackRegion (s.reg 2#5) 1664) 0 1184).Disjoint
    (regionSlice (stackRegion (s.reg 2#5) 1664) 1184 56)
  frameImage : (regionSlice (stackRegion (s.reg 2#5) 1664) 0 1184).Disjoint (reboundRVImage s)
  stackRead : ∀ p, (stackRegion (s.reg 2#5) 1664).Contains p → authority.readable p
  stackWrite : ∀ p, (stackRegion (s.reg 2#5) 1664).Contains p → authority.writable p
  imageRead : ∀ p, (reboundRVImage s).Contains p → authority.readable p

private theorem seedSliceAligned (sp : Addr) (off n : Nat)
    (h : sp.toNat % 16 = 0) (available : 1664 ≤ sp.toNat)
    (a : off % 8 = 0) (positive : 0 < n) (within : off + n ≤ 1664) :
    (regionSlice (stackRegion sp 1664) off n).base.toNat % 8 = 0 := by
  have stack := stackRegion_aligned sp 1664 h (by decide) available
  have bound : (stackRegion sp 1664).base.toNat + 1664 ≤ 2 ^ 64 :=
    stackRegion_valid sp 1664 available
  have nowrap : (stackRegion sp 1664).base.toNat + off < 2 ^ 64 := by omega
  change ((stackRegion sp 1664).base + BitVec.ofNat 64 off).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt nowrap]
  omega


theorem reboundSHA_regions (s : CPU) (a : Authority)
    (aligned : (s.reg 2#5).toNat % 16 = 0)
    (space : 1664 ≤ (s.reg 2#5).toNat)
    (image : (reboundRVImage s).Valid)
    (outside : (stackRegion (s.reg 2#5) 1664).Disjoint (reboundRVImage s))
    (read : ∀ p, (stackRegion (s.reg 2#5) 1664).Contains p → a.readable p)
    (write : ∀ p, (stackRegion (s.reg 2#5) 1664).Contains p → a.writable p)
    (text : ∀ p, (reboundRVImage s).Contains p → a.readable p) :
    RootSeedRegions s a := by
  let frame := stackRegion (s.reg 2#5) 1664
  have valid : frame.Valid := stackRegion_valid _ 1664 space
  have slice (off len : Nat) (fit : off + len ≤ 1664) :
      (regionSlice frame off len).Valid :=
    regionSlice_valid frame off len valid fit
  have apart (a b c d : Nat) (ordered : a + b ≤ c) (fits : c + d ≤ 1664) :
      (regionSlice frame a b).Disjoint (regionSlice frame c d) :=
    regionSlices_disjoint frame a b c d valid ordered fits
  have noImage (off n : Nat) (fit : off + n ≤ 1664) :
      (regionSlice frame off n).Disjoint (reboundRVImage s) :=
    disjoint_subsets outside (regionSlice_inside frame off n valid fit) (fun _ h => h)
  exact ⟨valid, slice 1184 56 (by decide), slice 1360 64 (by decide), slice 0 1184 (by decide),
    image, seedSliceAligned _ 1184 56 aligned space (by decide) (by decide) (by decide),
    seedSliceAligned _ 1360 64 aligned space (by decide) (by decide) (by decide),
    fun p h => apart 1184 56 1360 64 (by decide) (by decide) p h.symm,
    fun p h => apart 0 1184 1360 64 (by decide) (by decide) p h.symm,
    noImage 1360 64 (by decide), apart 0 1184 1184 56 (by decide) (by decide),
    noImage 0 1184 (by decide), read, write, text⟩

set_option maxRecDepth 8192 in
private theorem seedMemoryOfRegions (s call : CPU) (seed : Vector UInt8 32) (a : Authority)
    (places : ReboundSeedLayoutAt s call) (r : RootSeedRegions s a) :
    (callMemory (s.pc - 3040#64) call 56).Valid (descriptor seed) a := by
  obtain ⟨well, small, extent⟩ := seedDescriptor_valid seed
  refine ⟨well, small, extent, places.descriptor.symm ▸ r.inputValid,
    places.output.symm ▸ r.digestValid, places.frame.symm ▸ r.frameValid,
    places.code.symm ▸ r.imageValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [places.descriptor]; exact r.inputAligned
  · rw [places.output]; exact r.digestAligned
  · exact places.output.symm ▸ places.descriptor.symm ▸ r.digestInput
  · exact places.output.symm ▸ places.frame.symm ▸ r.digestFrame
  · exact places.output.symm ▸ places.code.symm ▸ r.digestImage
  · exact places.frame.symm ▸ places.descriptor.symm ▸ r.frameInput
  · exact places.frame.symm ▸ places.code.symm ▸ r.frameImage
  · intro p hit
    exact r.stackRead p (Crypto.HMACSHA256.regionSlice_inside _ 1184 56 r.stackValid (by change 1184 + 56 ≤ 1664; decide) p
      (places.descriptor ▸ hit))
  · intro p hit
    exact r.stackRead p (Crypto.HMACSHA256.regionSlice_inside _ 0 1184 r.stackValid (by change 0 + 1184 ≤ 1664; decide) p
      (places.frame ▸ hit))
  · exact places.code.symm ▸ r.imageRead
  · intro p hit
    exact r.stackWrite p (Crypto.HMACSHA256.regionSlice_inside _ 0 1184 r.stackValid (by change 0 + 1184 ≤ 1664; decide) p
      (places.frame ▸ hit))
  · intro p hit
    exact r.stackWrite p (Crypto.HMACSHA256.regionSlice_inside _ 1360 64 r.stackValid (by change 1360 + 64 ≤ 1664; decide) p
      (places.output ▸ hit))

set_option maxRecDepth 8192 in
theorem reboundSHA_entry {s : CPU} {seed : Vector UInt8 32} {a : Authority}
    (source : ExpandSeedPlacement (expandSave (publicKeyExpandEntry s)) seed)
    (regions : RootSeedRegions s a)
    (rootAligned : s.pc.toNat % 8 = 0)
    (stackAligned : (s.reg 2#5).toNat % 16 = 0)
    (space : 1664 ≤ (s.reg 2#5).toNat)
    (executable : ∀ fragment ∈ instructionSections, ∀ i < Crypto.Keccak256.byteLength fragment.2 + 2,
      a.executable (s.pc - 3040#64 + BitVec.ofNat 64 (fragment.1 + i)))
    (image : LinkedImage (s.pc - 3040#64) (reboundHashEntry (publicKeyExpandEntry s)))
    (codeAvailable : 3040 ≤ s.pc.toNat) :
    CallerEntry (s.pc - 3040#64) (reboundHashEntry (publicKeyExpandEntry s)) (descriptor seed) 56 a := by
  let start := reboundHashEntry (publicKeyExpandEntry s)
  let layout := reboundSeedLayout source
  have encoded := expandHashEntry_encodes (expandSave (publicKeyExpandEntry s)) seed source
  have mem := seedMemoryOfRegions s start seed a layout regions
  have sp : (start.reg 2#5).toNat = (s.reg 2#5).toNat - 480 := by
    rw [show start.reg 2#5 = _ from layout.stack, BitVec.toNat_sub_of_le (by omega : 480 ≤ (s.reg 2#5).toNat)]
    rfl
  have pos : (s.pc - 3040#64).toNat = s.pc.toNat - 3040 := by
    rw [BitVec.toNat_sub_of_le codeAvailable]
    rfl
  have link : (start.reg 1#5).toNat % 2 = 0 := by
    rw [show start.reg 1#5 = _ from layout.link]
    exact forwardEven s.pc 958 (by omega) (by decide)
  exact ⟨mem, encoded, mem.inputAligned, by rw [pos]; omega, executable, image, layout.pc,
    by rw [sp]; omega, by rw [sp]; omega, link⟩

end Crypto.Ed25519.PublicKey.RISCV64
