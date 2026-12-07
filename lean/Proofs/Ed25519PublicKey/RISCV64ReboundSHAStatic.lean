import Proofs.Ed25519PublicKey.RISCV64ReboundExpansionAdmission
import Proofs.Ed25519PublicKey.RISCV64ReboundLate

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.SHA512Blocks.RISCV64.Caller (CallerEntry callMemory logicalState)
open Crypto.SHA512Blocks.RISCV64.Caller.Seed (descriptor)
open Crypto.ARM64.Imported (read8_of_cell address_reconstruct caller_region_contains_offset)

def rvAuthority (s : CPU) : Authority :=
  ⟨(reboundRVScope s).protected, (reboundRVScope s).exclusive, (reboundRVScope s).protected⟩

structure RootSHAImageMemory (s : CPU) : Prop where
  ram : RAMWindow (s.pc - 3040#64) 3032
  separateStack : (stackRegion (s.reg 2#5) 1664).Disjoint (reboundRVImage s)
  separateOutput : (Crypto.Ed25519.PublicKey.outputRegion (s.reg 11#5)).Disjoint (reboundRVImage s)
  read : ∀ p, (reboundRVImage s).Contains p → s.mem.canRead p 1 = true
  fetch : ∀ p, (reboundRVImage s).Contains p → (s.mem.perm p).x = true
  text : Crypto.SHA512Blocks.RISCV64.Caller.LinkedImage (s.pc - 3040#64) s

private theorem containsRAM {region : Region} (win : RAMWindow region.base region.bytes)
    {p : Addr} (hit : region.Contains p) : RAMWindow p 1 := by
  obtain ⟨lo, hi⟩ := hit
  obtain ⟨floor, top⟩ := win
  exact ⟨by omega, by omega⟩

private theorem areaReadAt {s : CPU} {region : Region} (area : PointByteArea s region.base region.bytes)
    {p : Addr} (hit : region.Contains p) : s.mem.canRead p 1 = true := by
  let off := (p - region.base).toNat
  have address : region.base + BitVec.ofNat 64 off = p := address_reconstruct _ _
  have lt : off < region.bytes := by
    unfold off
    rw [BitVec.toNat_sub_of_le hit.1]
    have bound : p.toNat < region.base.toNat + region.bytes := hit.2
    have lower : region.base.toNat ≤ p.toNat := hit.1
    omega
  exact address ▸ area.read off lt

private theorem areaWriteAt {s : CPU} {region : Region} (area : PointByteArea s region.base region.bytes)
    {p : Addr} (hit : region.Contains p) : s.mem.canWrite p 1 = true := by
  let off := (p - region.base).toNat
  have address : region.base + BitVec.ofNat 64 off = p := address_reconstruct _ _
  have lt : off < region.bytes := by
    unfold off
    rw [BitVec.toNat_sub_of_le hit.1]
    have bound : p.toNat < region.base.toNat + region.bytes := hit.2
    have lower : region.base.toNat ≤ p.toNat := hit.1
    omega
  exact address ▸ area.write off lt

set_option maxRecDepth 8192 in
theorem reboundSHA_inclusion {s call : CPU} (layout : ReboundSeedLayoutAt s call)
    (rootFrameValid : (stackRegion (s.reg 2#5) 1664).Valid) :
    ∀ p, (callMemory (s.pc - 3040#64) call 56).scope.protected p → (reboundRVScope s).protected p := by
  have valid : (stackRegion (s.reg 2#5) 1664).Valid → ∀ off n (fits : off + n ≤ 1664), ∀ p,
      (regionSlice (stackRegion (s.reg 2#5) 1664) off n).Contains p →
      (stackRegion (s.reg 2#5) 1664).Contains p := fun h off n fit p hit =>
    regionSlice_inside _ off n h fit p hit
  intro p hit
  rcases hit with (h | h) | h | h
  · exact .inr (.inl (valid rootFrameValid 1184 56 (by decide) p (layout.descriptor ▸ h)))
  · exact .inl (.inr (layout.code ▸ h))
  · exact .inr (.inl (valid rootFrameValid 1360 64 (by decide) p (layout.output ▸ h)))
  · exact .inr (.inl (valid rootFrameValid 0 1184 (by decide) p (layout.frame ▸ h)))

private theorem stackSlicesInRoot {s call : CPU} (layout : ReboundSeedLayoutAt s call)
    (valid : (stackRegion (s.reg 2#5) 1664).Valid) :
    let m := callMemory (s.pc - 3040#64) call 56
    (∀ p, m.input.Contains p → (stackRegion (s.reg 2#5) 1664).Contains p) ∧
    (∀ p, m.digest.Contains p → (stackRegion (s.reg 2#5) 1664).Contains p) ∧
    (∀ p, m.frame.Contains p → (stackRegion (s.reg 2#5) 1664).Contains p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    exact regionSlice_inside _ 1184 56 valid (by change 1184 + 56 ≤ 1664; decide) p (layout.descriptor ▸ h)
  · intro p h
    exact regionSlice_inside _ 1360 64 valid (by change 1360 + 64 ≤ 1664; decide) p (layout.output ▸ h)
  · intro p h
    exact regionSlice_inside _ 0 1184 valid (by change 0 + 1184 ≤ 1664; decide) p (layout.frame ▸ h)

theorem reboundSHA_RAM {s call : CPU} (layout : ReboundSeedLayoutAt s call)
    (rom : RootSHAImageMemory s) (frame : PointByteArea s (s.reg 2#5 - 1664#64) 1664)
    (valid : (stackRegion (s.reg 2#5) 1664).Valid) :
    ∀ p, (callMemory (s.pc - 3040#64) call 56).scope.protected p → RAMWindow p 1 := by
  have facts := stackSlicesInRoot layout valid
  have frameRAM : RAMWindow (stackRegion (s.reg 2#5) 1664).base (stackRegion (s.reg 2#5) 1664).bytes := frame.ram
  intro p hit
  rcases hit with (input | code) | output | work
  · exact containsRAM frameRAM (facts.1 p input)
  · exact containsRAM rom.ram (layout.code ▸ code)
  · exact containsRAM frameRAM (facts.2.1 p output)
  · exact containsRAM frameRAM (facts.2.2 p work)

set_option maxRecDepth 8192 in
theorem reboundSHA_physical {s call : CPU} {seed : Vector UInt8 32} {P : Addr → Prop} {es}
    (layout : ReboundSeedLayoutAt s call)
    (rom : RootSHAImageMemory s) (frame : PointByteArea s (s.reg 2#5 - 1664#64) 1664)
    (valid : (stackRegion (s.reg 2#5) 1664).Valid)
    (path : BorrowedSailTrace P s es call)
    (entry : CallerEntry (s.pc - 3040#64) call (descriptor seed) 56 (rvAuthority s)) :
    PhysicalGrants ((logicalState (callMemory (s.pc - 3040#64) call 56) (descriptor seed) call).mem)
      call.mem := by
  let m := callMemory (s.pc - 3040#64) call 56
  have facts := stackSlicesInRoot layout valid
  have area : PointByteArea call (stackRegion (s.reg 2#5) 1664).base (stackRegion (s.reg 2#5) 1664).bytes :=
    frame.copy path.permissions path.keepsRead
  refine ⟨?_, ?_, ?_⟩
  · intro p read
    rcases Crypto.Keccak256.read_bound read with header | payload | frame | image
    · exact areaReadAt area (facts.1 p (entry.memory.header_inside header))
    · exact areaReadAt area (facts.1 p (entry.memory.payload_inside payload))
    · exact areaReadAt area (facts.2.2 p frame)
    · exact path.keepsRead p 1 (rom.read p (layout.code ▸ image))
  · intro p w
    have inside : (stackRegion (s.reg 2#5) 1664).Contains p := by
      rcases Crypto.Keccak256.write_bound w with digest | frame
      · exact facts.2.1 p digest
      · exact facts.2.2 p frame
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (areaWriteAt area inside) 0 (by decide)
  · intro p x
    rw [path.permissions]
    exact rom.fetch p (layout.code ▸ Crypto.Keccak256.exec_bound x)

end Crypto.Ed25519.PublicKey.RISCV64
