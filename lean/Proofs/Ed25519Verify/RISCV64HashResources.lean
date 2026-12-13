import Proofs.Ed25519Verify.RISCV64PrefixCopy

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.Hash.RISCV64 (WrapperText UpdateText shaBase shaRegion ivBase initBase finalBase
  updateBase wrapperRegion unixImage)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset canRead_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def WorkCursor.hashText {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s) : Hash.Text base s := by
  let b := base + 0x280#64
  let r := shaRegion b
  let v := q.linked.hash
  have valid : r.Valid := v.sha.noWrap
  have fixed (p : Addr) (h : r.Contains p) : s.mem.cells p = root.mem.cells p := by
    have inside := q.linked.hashSHA p h
    exact c.fixed p (q.key.caller.holds p inside) (fun f => q.key.caller.codeApart p ⟨f, inside⟩)
      (fun f => q.key.flagText p ⟨f, inside⟩)
  have same (i : Nat) (fit : i < 3032) : s.mem.cells (r.base + BitVec.ofNat 64 i) =
      root.mem.cells (r.base + BitVec.ofNat 64 i) :=
    fixed _ (caller_region_contains_offset r valid i fit)
  have has {off len p} (fit : off + len ≤ 3032) (h : (regionSlice r off len).Contains p) : text.Contains p :=
    q.linked.hashSHA p (regionSlice_inside r off len valid fit p h)
  have wrap : CallerText unixImage b (byteLength unixImage + 2) root :=
    ⟨v.wrapper.loaded, v.wrapper.placement.window, v.wrapper.placement.executable, by omega⟩
  let wrap' := c.code wrap q.linked.hashWrapper
  refine ⟨⟨⟨wrap'.ram, wrap'.exec, v.wrapper.placement.packed⟩, wrap'.loaded, v.wrapper.even⟩,
    c.code v.init (fun p h => has (off := 96) (len := 82) (by decide) h),
    c.code v.final (fun p h => has (off := 464) (by decide) h),
    ⟨v.update.aligned, v.update.ram,
      c.code v.update.code (fun p h => has (off := 176) (by decide) h), ?_,
      c.code v.update.blocks (fun p h => has (off := 784) (len := 1540) (by decide)
        (by simpa only [updateBase, regionSlice, BitVec.add_assoc] using h)), ?_⟩,
    v.sha, ?_, ?_⟩
  · let addr := updateBase b + BitVec.ofNat 64 (byteLength Crypto.SHA512CallerRebindImage.RISCV64.update)
    have h (i : Nat) (hi : i < 2) : s.mem.read8 (addr + BitVec.ofNat 64 i) =
        root.mem.read8 (addr + BitVec.ofNat 64 i) := by
      apply read8_of_cell
      have eq : addr + BitVec.ofNat 64 i = r.base +
          BitVec.ofNat 64 (176 + byteLength Crypto.SHA512CallerRebindImage.RISCV64.update + i) := by
        simp only [addr, r, shaRegion, updateBase, BitVec.ofNat_add, BitVec.add_assoc]
      rw [eq]
      apply same
      have size : byteLength Crypto.SHA512CallerRebindImage.RISCV64.update ≤ 2854 := by decide +kernel
      omega
    have left := h 0 (by decide)
    have right := h 1 (by decide)
    exact (show s.mem.read16 addr = root.mem.read16 addr by
      simp only [Arm64.Memory.read16, BitVec.add_zero] at left right ⊢
      rw [left, right]).trans v.update.suffix
  · intro i
    apply Eq.trans _ (v.update.table i)
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    have eq : updateBase b + 2152#64 + Crypto.SHA512Block.RISCV64.wordOffset i.val +
        BitVec.ofNat 64 j.val = r.base + BitVec.ofNat 64 (2328 + 8 * i.val + j.val) := by
      change (shaBase b + 176#64 + 2152#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) =
        shaBase b + BitVec.ofNat 64 (2328 + 8 * i.val + j.val)
      rw [BitVec.ofNat_add, BitVec.ofNat_add]
      bv_omega
    rw [eq]
    exact same _ (by have := i.isLt; have := j.isLt; omega)
  · intro p h
    rw [canRead_cells_eq _ _ _ _ (fun i hi => by
      have zero : i = 0 := by omega
      simpa only [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using fixed p h)]
    exact v.shaRead p h
  · intro i
    apply Eq.trans _ (v.initial i)
    apply read8_of_cell
    change s.mem.cells (r.base + 2968#64 + BitVec.ofNat 64 i.val) =
      root.mem.cells (r.base + 2968#64 + BitVec.ofNat 64 i.val)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2968 = 2968#64 from rfl, ← BitVec.ofNat_add]
    exact same _ (by have := i.isLt; omega)

def WorkCursor.hashLayout {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s) :
    Hash.Layout base root s (workScope root scope) q.message q.extent := by
  have apart {r : Region} (inside : ∀ p, r.Contains p → text.Contains p) : (rootFrame root).Disjoint r :=
    fun p h => q.key.caller.codeApart p ⟨h.1, inside p h.2⟩
  have far {r : Region} (inside : ∀ p, r.Contains p → text.Contains p) : (flagArea root).Disjoint r :=
    fun p h => q.key.flagText p ⟨h.1, inside p h.2⟩
  have counts := c.read q.linked.count (apart q.linked.countInside) (far q.linked.countInside)
  have msg := c.read q.descriptor q.descriptorFrame q.descriptorFlag
  refine ⟨q.key.caller.aligned, c.stack, counts, ?_, ?_, msg, q.descriptorAligned, q.descriptorLayout,
    q.descriptorFit, q.descriptorValue.preserved q.descriptorLayout q.descriptorFit q.descriptor.ram.noWrap
      (fun p h => c.fixed p (q.descriptor.holds p h) (fun hit => q.descriptorFrame p ⟨hit, h⟩)
        (fun hit => q.descriptorFlag p ⟨hit, h⟩)),
    q.countFit, fun _ => Or.inl, fun p h => q.holdsText p (q.linked.hashWrapper p h),
    fun p h => q.holdsText p (q.linked.hashSHA p h), apart q.linked.countInside,
    q.descriptorFrame, apart q.linked.hashWrapper, apart q.linked.hashSHA⟩
  · rw [canRead_cells_eq _ _ _ _ (fun i hi => by
      have hit := caller_region_contains_offset (Hash.countArea base) counts.ram.noWrap i hi
      exact c.fixed _ (q.linked.count.holds _ hit) (fun h => apart q.linked.countInside _ ⟨h, hit⟩)
        (fun h => far q.linked.countInside _ ⟨h, hit⟩))]
    exact q.linked.countRead
  · have fixed := c.keepsWord q.linked.count (apart q.linked.countInside) (far q.linked.countInside) 0 (by change 0 + 8 ≤ 8; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at fixed
    exact fixed.trans q.linked.countValue

end Crypto.Ed25519.Verify.RISCV64
