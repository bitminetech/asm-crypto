import Proofs.KzgFrInverse.RISCVRoundGrants

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion resultRegion)
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

private theorem right_of_acc {s : CPU} (valid : (roundStack s).Valid) :
    (accumulatorArea s).Disjoint (copyArea s) := by
  rw [copy_area_slice]
  exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change 144 ≤ 144; decide)

private theorem right_of_stack {s : CPU} (valid : (roundStack s).Valid) :
    (innerStack s).Disjoint (copyArea s) := by
  rw [copy_area_slice]
  exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change 144 ≤ 144; decide)

private theorem round_slot_outside {s : CPU} (region : Region) (valid : (roundStack s).Valid)
    (separated : (roundStack s).Disjoint region) :
    (innerStack s).Disjoint region ∧ (accumulatorArea s).Disjoint region := by
  refine ⟨fun p h => separated _ ⟨?_, h.2⟩, fun p h => separated _ ⟨?_, h.2⟩⟩
  · exact regionSlice_inside _ 0 80 valid (by change 80 ≤ 144; decide) p h.1
  · exact regionSlice_inside _ 80 32 valid (by change 112 ≤ 144; decide) p h.1

theorem RoundProductResult.outside_round {site : ProductSite} {base : Addr} {s t : CPU} {a b : Fr}
    (ran : RoundProductResult site base s t a b) (pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (valid : (roundStack s).Valid) (p : Addr) (outside : ¬(roundStack s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  have areas := site.areas pc
  apply ran.frame
  · rw [areas.scratch]
    exact fun h => outside (regionSlice_inside _ 0 80 valid (by change 80 ≤ 144; decide) p h)
  · rw [areas.output]
    exact fun h => outside (regionSlice_inside _ 80 32 valid (by change 112 ≤ 144; decide) p h)

theorem RoundProductResult.read_outside {site : ProductSite} {base : Addr} {s t : CPU} {a b : Fr}
    (ran : RoundProductResult site base s t a b) (pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (known : (roundStack s).Valid) (target : Region) (valid : target.Valid)
    (apart : (roundStack s).Disjoint target) (off : Nat) (fits : off + 8 ≤ target.bytes) :
    t.mem.read64 (target.base + BitVec.ofNat 64 off) = s.mem.read64 (target.base + BitVec.ofNat 64 off) := by
  have areas := site.areas pc
  have frame := round_slot_outside target known apart
  exact ran.keeps_block target valid (areas.scratch.symm ▸ frame.1) (areas.output.symm ▸ frame.2) off fits

theorem RoundProductResult.keeps_copy {site : ProductSite} {base : Addr} {s t : CPU} {a b : Fr}
    (ran : RoundProductResult site base s t a b) (pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (valid : (roundStack s).Valid) :
    readLimbs t.mem (copyAddress t) = readLimbs s.mem (copyAddress s) := by
  have areas := site.areas pc
  have validCopy : (copyArea s).Valid := by
    rw [copy_area_slice]
    exact regionSlice_valid _ _ _ valid (by change 144 ≤ 144; decide)
  have cells (i : Nat) (fits : i + 8 ≤ 32) := ran.keeps_block (copyArea s) validCopy
    (areas.scratch.symm ▸ right_of_stack valid) (areas.output.symm ▸ right_of_acc valid) i fits
  have offset (i : Nat) (fits : i + 8 ≤ 32) :
      t.mem.read64 (copyAddress s + BitVec.ofNat 64 i) = s.mem.read64 (copyAddress s + BitVec.ofNat 64 i) :=
    cells i fits
  have zero := offset 0 (by decide)
  change t.mem.read64 (copyAddress s + 0#64) = _ at zero
  simp only [BitVec.add_zero] at zero
  have address : copyAddress t = copyAddress s := congrArg (· + 32#64) ran.registers.stack
  simp only [address, readLimbs, zero, offset 8 (by decide), offset 16 (by decide), offset 24 (by decide)]

theorem RoundMemory.after_product {site : ProductSite} {base : Addr} {s t : CPU} {a b : Fr}
    (before : RoundMemory base s) (ran : RoundProductResult site base s t a b)
    (pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset) : RoundMemory base t := by
  have path := ran.path
  have permissions := path.keeps_permissions
  have sameStack : roundStack t = roundStack s :=
    congrArg (fun p => (⟨p - 80#64, 144⟩ : Region)) ran.registers.stack
  have read (p : Addr) (given : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
    have byte (m : Arm64.Memory) : (Access.read p .byte).permitted m = m.canRead p 1 := by
      simp [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one]
    have stable := path.keeps_access (.read p .byte) (by rwa [byte])
    rwa [byte] at stable
  have write (p : Addr) : t.mem.canWrite p 1 = s.mem.canWrite p 1 := by
    unfold Arm64.Memory.canWrite
    exact Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm permissions (fun p => p.w && !p.x) p 1
  have same (off : Nat) (fits : off + 8 ≤ 40) := ran.read_outside pc before.frame (modulusArea base)
    before.pool before.poolSeparate off fits
  refine ⟨sameStack.symm ▸ before.frame, ?_, ?_, ?_, before.pool, before.poolAligned, sameStack.symm ▸ before.poolSeparate,
    fun p h => read p (before.poolRead p h), ?_, ?_, ?_, ?_⟩
  · rw [ran.registers.stack]
    exact before.aligned
  · intro p h
    exact read p (before.stackRead p (sameStack ▸ h))
  · intro p h
    rw [write]
    exact before.stackWrite p (sameStack ▸ h)
  · have low : t.mem.read64 (modulusArea base).base = s.mem.read64 (modulusArea base).base := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same 0 (by decide)
    simpa only [readLimbs, low, same 8 (by decide), same 16 (by decide), same 24 (by decide)] using before.modulusMatches
  · exact (same 32 (by decide)).trans before.inverseMatches
  · rw [ran.output]
    exact encoded_canonical (a * b)
  · rw [ran.keeps_copy pc before.frame]
    exact before.canonicalCopy

end Crypto.Kzg.FrInverse.RISCV64
