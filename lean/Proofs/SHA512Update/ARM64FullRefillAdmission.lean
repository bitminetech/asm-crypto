import Proofs.SHA512Update.ARM64RefillAdmission
import Proofs.SHA512Update.ARM64FullRefill

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.SHA512Block.RISCV64 (wordOffset)

structure UpdateImage (base : Word) (entry : Arm64.State) : Prop where
  valid : (codeRegion base).Valid
  separateContext : (initialContext entry).Disjoint (codeRegion base)
  separateFrame : (initialFrame entry).Disjoint (codeRegion base)
  separateContextFrame : (initialContext entry).Disjoint (initialFrame entry)
  contextRead : ∀ p, (initialContext entry).Contains p → entry.mem.canRead p 1 = true
  frameRead : ∀ p, (initialFrame entry).Contains p → entry.mem.canRead p 1 = true
  imageRead : ∀ p, (codeRegion base).Contains p → entry.mem.canRead p 1 = true
  blockCode : (blockProgram (base + 544#64)).CodeLoaded entry.mem
  single : entry.mem.read64 (base + 2184#64) = 1#64
  table : ∀ i : Fin 80, entry.mem.read64 (base + 1480#64 + wordOffset i.val) = roundConstant i

theorem full_refill_place_from_regions {base : Word} {entry : Arm64.State} (opening : Opening base entry)
    (desc : DescriptorPlacement entry) (memory : UpdateMemory entry) (image : UpdateImage base entry)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat) :
    FullRefillPlacement base (described entry) (refillCount entry) := by
  let s := described entry
  let n := refillCount entry
  let k := (fill entry).toNat
  let gate := refillRouted s n
  let dst := regionSlice (initialContext entry) (72 + k) n
  let count := regionSlice (initialContext entry) 64 8
  have pre := described_replays opening desc
  have copy := refill_copy_grants opening desc memory active
  have view := refill_view s n copy
  have site : s.pc = base + 64#64 := pre.cursor.trans (congrArg (base + ·) (if_neg active))
  have kBound : k < 128 := by
    change (fill entry).toNat < 128
    rw [fill_size]
    exact Nat.mod_lt _ (by decide)
  have needed : n = 128 - k := Nat.min_eq_right (by omega)
  have after : gate.readReg64 .x22 = 128#64 := by
    rw [show gate.readReg64 .x22 = _ from view.filled, pre.fillCount,
      ← show BitVec.ofNat 64 k = fill entry from BitVec.ofNat_toNat 64 _, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega : k + n = 128)
  have branch := refill_gate_effect (refillCopied s n)
  have filled : gate.readReg64 .x22 = (refillCopied s n).readReg64 .x22 := by
    unfold Arm64.State.readReg64
    rw [show gate.regs = _ from branch.2.1, show gate.sp = _ from branch.2.2.1]
  have full : 128 ≤ ((refillCopied s n).readReg64 .x22).toNat := by
    rw [← filled, after]
    decide
  obtain ⟨⟨_, leading⟩, _, _⟩ := full_refill_to_call site pre.live pre.text copy full
  obtain ⟨_, first⟩ := pre.path
  have path := first.append leading
  have context : contextRegion gate = initialContext entry := by
    unfold contextRegion initialContext
    rw [view.context, pre.context]
  have frame : frameRegion gate = regionSlice (initialFrame entry) 0 640 := by
    unfold frameRegion regionSlice
    change (⟨gate.sp - 640#64, 640⟩ : Crypto.Baseline.Region) =
      ⟨entry.sp - 752#64 + BitVec.ofNat 64 0, 640⟩
    rw [view.stack, pre.stack, BitVec.sub_sub, show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero]
    rfl
  have frameFits : 0 + 640 ≤ (initialFrame entry).bytes := by change 640 ≤ 752; decide
  have frameIn (p : Word) (h : (frameRegion gate).Contains p) : (initialFrame entry).Contains p := by
    rw [frame] at h
    exact regionSlice_inside _ _ _ opening.frameValid frameFits _ h
  have saveFits : 640 + 112 ≤ (initialFrame entry).bytes := by change 752 ≤ 752; decide
  have savePart : saveArea entry = regionSlice (initialFrame entry) 640 112 := by
    have savedBase : entry.sp - 112#64 = entry.sp - 752#64 + 640#64 := by bv_omega
    exact congrArg (fun ptr => (⟨ptr, 112⟩ : Crypto.Baseline.Region)) savedBase
  have dstFits : 72 + k + n ≤ (initialContext entry).bytes := by
    change 72 + k + n ≤ 200
    omega
  have countFits : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
  have dest : s.readReg64 .x19 + 72#64 + s.readReg64 .x22 = dst.base := by
    rw [pre.context, pre.fillCount]
    change _ = entry.readReg64 .x0 + BitVec.ofNat 64 (72 + k)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 k = fill entry from BitVec.ofNat_toNat 64 _]
  have static (p : Word) (h : (codeRegion base).Contains p) : gate.mem.cells p = entry.mem.cells p := by
    have noCtx : ¬ (initialContext entry).Contains p := fun touch => image.separateContext p ⟨touch, h⟩
    have noStack : ¬ (initialFrame entry).Contains p := fun touch => image.separateFrame p ⟨touch, h⟩
    have noCopy : ¬ dst.Contains p := fun hit =>
      noCtx (regionSlice_inside _ _ _ opening.ctxValid dstFits _ hit)
    have noCount : ¬ count.Contains p := fun hit =>
      noCtx (regionSlice_inside _ _ _ opening.ctxValid countFits _ hit)
    have noSave : ¬ (saveArea entry).Contains p := by
      rw [savePart]
      intro touch
      exact noStack (regionSlice_inside _ _ _ opening.frameValid saveFits _ touch)
    have gap := caller_outside_delta dst (regionSlice_valid _ _ _ opening.ctxValid dstFits) p noCopy
    exact (view.outside p (by rw [dest]; exact gap)).trans
      (described_cells opening _ noSave
        (caller_outside_delta count (regionSlice_valid _ _ _ opening.ctxValid countFits) p noCount))
  have span (off : Nat) (fit : off + 8 ≤ (codeRegion base).bytes) :
      gate.mem.read64 (base + BitVec.ofNat 64 off) = entry.mem.read64 (base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    apply static
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ image.valid _ (by have := j.isLt; omega)
  refine ⟨site, pre.live, pre.text, copy, full, ?_⟩
  refine ⟨context ▸ opening.ctxValid, ?_, image.valid, context ▸ image.separateContext,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, path.keepsCode image.blockCode, ?_, ?_⟩
  · rw [frame]; exact regionSlice_valid _ _ _ opening.frameValid frameFits
  · intro p both
    exact image.separateFrame p ⟨frameIn p both.1, both.2⟩
  · intro p both
    exact image.separateContextFrame p ⟨context ▸ both.1, frameIn p both.2⟩
  · intro p hit
    exact path.keepsReadable _ _ (image.contextRead p (context ▸ hit))
  · intro p hit
    exact path.keepsWritable _ _ (memory.contextWrite p (context ▸ hit))
  · intro p hit
    exact path.keepsReadable _ _ (image.frameRead p (frameIn p hit))
  · intro p hit
    exact path.keepsWritable _ _ (opening.stackWrite p (frameIn p hit))
  · intro p hit
    exact path.keepsReadable _ _ (image.imageRead p hit)
  · exact (span 2184 (by change 2192 ≤ 2192; decide)).trans image.single
  · intro i
    have offset : base + 1480#64 + wordOffset i.val = base + BitVec.ofNat 64 (1480 + 8 * i.val) := by
      unfold wordOffset
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [offset]
    have hold := span (1480 + 8 * i.val) (by change 1480 + 8 * i.val + 8 ≤ 2192; have := i.isLt; omega)
    rw [← offset] at hold
    rw [← offset]
    exact hold.trans (image.table i)

end Crypto.SHA512Update.ARM64
