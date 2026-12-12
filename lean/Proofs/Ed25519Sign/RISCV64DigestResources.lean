import Proofs.Ed25519Sign.RISCV64Digest
import Proofs.Ed25519Sign.RISCV64ChildStage

namespace Crypto.Ed25519.Sign.RISCV64.Digest

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset canRead_cells_eq)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)
open Crypto.Ed25519.Hash.RISCV64 (WrapperText UpdateText shaBase shaRegion ivBase initBase finalBase
  updateBase wrapperRegion unixImage)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.Reference (ByteList)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def Text.advance {base root scope n} {env : Environment scope} {tick m s events next out}
    (text : Text base s) (layout : Layout base root scope n)
    (ran : Run env tick m s events next out) (held : Owned scope events) : Text base out := by
  let coreRegion := shaRegion (hashBase base)
  have coreValid : coreRegion.Valid := by
    change (shaBase (hashBase base)).toNat + 3032 ≤ 2 ^ 64
    exact text.sha.noWrap
  have sharedSlice {off len p} (fit : off + len ≤ 3032)
      (h : (regionSlice coreRegion off len).Contains p) : scope.shared p :=
    layout.sha p (regionSlice_inside coreRegion off len coreValid (show off + len ≤ coreRegion.bytes from fit) p h)
  have sameWord {off : Nat} (fits : off + 8 ≤ 3032) :
      out.mem.read64 (coreRegion.base + BitVec.ofNat 64 off) =
        s.mem.read64 (coreRegion.base + BitVec.ofNat 64 off) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ran.keepsShared held layout.separate (layout.sha _ (caller_region_contains_offset coreRegion
      coreValid _ (by change _ < 3032; have := j.isLt; omega)))
  have wrap : CallerText unixImage (hashBase base) (byteLength unixImage + 2) s :=
    ⟨text.wrapper.loaded, text.wrapper.placement.window, text.wrapper.placement.executable, by omega⟩
  let wrap' := advanceText ran held layout.separate wrap layout.wrapper
  refine ⟨⟨⟨wrap'.ram, wrap'.exec, text.wrapper.placement.packed⟩, wrap'.loaded, text.wrapper.even⟩,
    advanceText ran held layout.separate text.init
      (fun p h => sharedSlice (off := 96) (len := 82) (by decide) h),
    advanceText ran held layout.separate text.final
      (fun p h => sharedSlice (off := 464) (by decide) h),
    ⟨text.update.aligned, text.update.ram,
      advanceText ran held layout.separate text.update.code (fun p h => sharedSlice (off := 176) (by decide) h),
      ?_, advanceText ran held layout.separate text.update.blocks
        (fun p h => sharedSlice (off := 784) (len := 1540) (by decide) (by simpa only [updateBase, regionSlice, BitVec.add_assoc] using h)),
      ?_⟩,
    text.sha, (fun p hit => ran.keepsReadable (.inl (layout.sha p hit)) (text.shaRead p hit)), ?_⟩
  · let addr := updateBase (hashBase base) + BitVec.ofNat 64 (byteLength Crypto.SHA512CallerRebindImage.RISCV64.update)
    have b (i : Nat) (fit : i < 2) : out.mem.read8 (addr + BitVec.ofNat 64 i) = s.mem.read8 (addr + BitVec.ofNat 64 i) := by
      apply sharedByte ran held layout.separate
      apply layout.sha
      have eq : addr + BitVec.ofNat 64 i = coreRegion.base +
          BitVec.ofNat 64 (176 + byteLength Crypto.SHA512CallerRebindImage.RISCV64.update + i) := by
        simp only [addr, coreRegion, shaRegion, updateBase, BitVec.ofNat_add, BitVec.add_assoc]
      rw [eq]
      exact caller_region_contains_offset coreRegion coreValid _
        (by change 176 + byteLength Crypto.SHA512CallerRebindImage.RISCV64.update + i < 3032
            have size : byteLength Crypto.SHA512CallerRebindImage.RISCV64.update ≤ 2854 := by decide +kernel
            omega)
    have left := b 0 (by decide)
    have right := b 1 (by decide)
    exact (show out.mem.read16 addr = s.mem.read16 addr by
      simp only [Arm64.Memory.read16, BitVec.ofNat, BitVec.add_zero] at left right ⊢
      rw [left, right]).trans text.update.suffix
  · intro i
    have fits : 2328 + 8 * i.val + 8 ≤ 3032 := by have := i.isLt; omega
    have h := sameWord (off := 2328 + 8 * i.val) fits
    have eq : coreRegion.base + BitVec.ofNat 64 (2328 + 8 * i.val) =
        updateBase (hashBase base) + 2152#64 + Crypto.SHA512Block.RISCV64.wordOffset i.val := by
      change shaBase (hashBase base) + BitVec.ofNat 64 (2328 + 8 * i.val) =
        shaBase (hashBase base) + 176#64 + 2152#64 + BitVec.ofNat 64 (8 * i.val)
      rw [BitVec.ofNat_add]
      bv_omega
    rw [eq] at h
    exact h.trans (text.update.table i)
  · intro j
    have hit : coreRegion.Contains (ivBase (hashBase base) + BitVec.ofNat 64 j.val) := by
      change coreRegion.Contains (coreRegion.base + 2968#64 + BitVec.ofNat 64 j.val)
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2968 = 2968#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset coreRegion coreValid _ (by change _ < 3032; have := j.isLt; omega)
    exact (sharedByte ran held layout.separate (layout.sha _ hit)).trans (text.initial j)

def Message.advance {base root scope n} {env : Environment scope} {tick m s events next out message}
    (source : Message root s message n) (layout : Layout base root scope n)
    (ran : Run env tick m s events next out) (held : Owned scope events) : Message root out message n :=
  ⟨source.ram, source.aligned, source.layout, source.fit,
    source.encoded.preserved source.layout source.fit source.ram.noWrap
      (fun p h => ran.keepsShared held layout.separate (layout.message p h)),
    fun p h => ran.keepsReadable (.inl (layout.message p h)) (source.read p h)⟩

def Literals.advance {base root scope n} {env : Environment scope} {tick m s events next out}
    (lits : Literals base s) (layout : Layout base root scope n)
    (ran : Run env tick m s events next out) (held : Owned scope events) : Literals base out := by
  have fixed (slot : Slot) (j : Nat) (fit : j < 8) := ran.keepsShared held layout.separate
      (layout.literals slot _ (caller_region_contains_offset (countRegion slot base) (lits.ram slot).noWrap j fit))
  refine ⟨lits.ram, lits.aligned, fun slot => (canRead_cells_eq _ _ _ _ (fixed slot)).trans (lits.readable slot), ?_⟩
  intro slot
  exact (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun j => fixed slot j.val j.isLt)).trans (lits.count slot)

end Crypto.Ed25519.Sign.RISCV64.Digest
