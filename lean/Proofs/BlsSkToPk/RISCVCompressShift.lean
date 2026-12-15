import Proofs.BlsSkToPk.RISCVCompressStatic

namespace Crypto.BlsG1Compress.RISCV64

set_option maxRecDepth 20000

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpMul.RISCV64 (readLimbs)


open Crypto.BlsSkToPk.RISCV64 (AtCompress layoutAt imagesAt keep_read)
open Crypto.RISCV64.Linked (Replay)
theorem sk_stable {base : Addr} {u s : CPU} (known : AffineConstants base u)
    (keep : ∀ p, constantsMember base u p → s.mem.cells p = u.mem.cells p) : AffineConstants base s := by
  have ex : readLimbs s.mem (exponentArea base).base = readLimbs u.mem (exponentArea base).base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ known.exponent.extent
    exact fun p h => keep p (.inl (.inl h))
  have one : readLimbs s.mem (oneArea base).base = readLimbs u.mem (oneArea base).base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ known.one.extent
    exact fun p h => keep p (.inl (.inr (.inl h)))
  have modValid : (⟨(modulusArea base).base, 48⟩ : Region).Valid := by
    have h := known.modulus.extent
    change (modulusArea base).base.toNat + 56 ≤ 2^64 at h
    change (modulusArea base).base.toNat + 48 ≤ 2^64
    omega
  have mod : readLimbs s.mem (modulusArea base).base = readLimbs u.mem (modulusArea base).base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ modValid
    intro p h
    apply keep p ∘ Or.inl ∘ Or.inr ∘ Or.inr
    have upper := h.2
    change p.toNat < (modulusArea base).base.toNat + 48 at upper
    exact ⟨h.1, by change p.toNat < (modulusArea base).base.toNat + 56; omega⟩
  have inv : s.mem.read64 ((modulusArea base).base + 48#64) =
      u.mem.read64 ((modulusArea base).base + 48#64) := by
    apply read64_eq_of_cells
    intro i
    apply keep _ ∘ Or.inl ∘ Or.inr ∘ Or.inr
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ known.modulus.extent _ (by change 48 + i.val < 56; have := i.isLt; omega)
  exact ⟨known.exponent, known.one, known.modulus, (congrArg Crypto.BlsFpNeg.Words.value ex).trans known.exponentValue,
    (congrArg Crypto.BlsFpNeg.Words.value one).trans known.oneValue, mod.trans known.modulusValue,
    inv.trans known.inverseValue⟩


theorem SkData.shift {base : Addr} {u s : CPU} {e}
    (d : SkData base u) (h : AtCompress u s) (path : Replay (imagesAt u) u e s)
    (away : ∀ p, codeMember base u p ∨ constantsMember base u p → ¬(layoutAt u).area.Contains p) :
    SkData base s := by
  have keep (p) (hit : constantsMember base u p) := h.frame p (away p (.inr hit))
  refine ⟨?_,?_,?_,?_,?_,sk_stable d.affineConstants keep,d.signWindow,?_,?_⟩
  · intro i
    rw [codeArea,sk_address base u s i]
    exact d.validCode i
  · intro i
    rw [sk_address base u s i]
    intro j lt
    have inside := caller_region_contains_offset _ (d.validCode i) j
      (show j < Crypto.Keccak256.byteLength i.bytes+2 by omega)
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
      (h.frame _ (away _ (.inl ⟨i,inside⟩))))).trans (d.loaded i j lt)
  · intro i
    rw [sk_address base u s i]
    have x := d.placement i
    refine ⟨x.window,?_,x.packed⟩
    simpa only [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permissions]
      using x.executable
  · intro i
    rw [sk_address base u s i];exact d.codeAligned i
  · intro p hit
    rw [sk_constants base u s p] at hit
    exact keep_read path p (d.readConstants p hit)
  · rw [← d.signModulus]
    exact Crypto.BlsSkToPk.RISCV64.stable_words_preserved u s _ d.signWindow.extent
      (fun p z => away p (.inr (.inr (.inr z.2))) z.1) h.frame (by decide : 48 ≤ 56)
  · rw [← d.signInverse]
    exact Crypto.BlsSkToPk.RISCV64.stable_word_preserved u s _ d.signWindow.extent
      (fun p z => away p (.inr (.inr (.inr z.2))) z.1) h.frame 48 (by decide : 48+8 ≤ 56)

end Crypto.BlsG1Compress.RISCV64
