import Proofs.KzgFrInverse.X86Layout

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (HmacRoutine enteredFrame frame_saved_word frame_saved_outside savedBase savedOffset)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64 savedReg)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.BlsG1Neg (copyRegion)

def powerLink (s : Cpu) : Region := regionSlice (totalStack s) 168 8
def innerSaves (s : Cpu) : Region := regionSlice (totalStack s) 120 48

theorem same_cell_of_read {m n : Mem} {p : Val} (same : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by
  simp only [byteView, Arm64.Memory.ofFn, same]

theorem read64_in_region {m n : Mem} (r : Region) (valid : r.Valid) (off : Nat) (fits : off + 8 ≤ r.bytes)
    (agree : ∀ p, r.Contains p → (byteView m).cells p = (byteView n).cells p) :
    m.readSize .q (r.base + BitVec.ofNat 64 off) = n.readSize .q (r.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64 m, byteView_read64 n]
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact agree _ (caller_region_contains_offset r valid _ (by have := i.isLt; omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem Invocation.base_copy_memory {base : Val} (c : Invocation base) :
    byteView (baseCopied c.cpu).mem = writeWords (byteView (savedPowerFrame c.cpu).mem) (copySlot c.cpu).base
      (fun i => (byteView (savedPowerFrame c.cpu).mem).read64 ((inputArea c.cpu).base + BitVec.ofNat 64 (8 * i))) 4 := by
  obtain ⟨src, dst, _, _⟩ := c.copy_addresses
  have exactCopy := copy_memory (baseCopyInput c.cpu) c.setup_pointers.copiesLive
    (src.symm ▸ c.inputExtent) (dst.symm ▸ c.slice_valid 80 32 (by decide))
    (by rw [src, dst]; exact fun p hit => c.stackInput p ⟨c.inside_stack 80 32 (by decide) p hit.2, hit.1⟩)
  have mem : (baseCopyInput c.cpu).mem = (savedPowerFrame c.cpu).mem :=
    input_cursors_memory (savedPowerFrame c.cpu) c.setup_pointers.frameLive
  change byteView (baseCopied c.cpu).mem = _ at exactCopy
  rw [mem, c.setup_pointers.src, c.setup_pointers.dst] at exactCopy
  exact exactCopy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem Invocation.one_copy_memory {base : Val} (c : Invocation base) :
    byteView (initialized c.cpu).mem = writeWords (byteView (baseCopied c.cpu).mem) (accumulatorSlot c.cpu).base
      (fun i => (byteView (baseCopied c.cpu).mem).read64 ((linkedOne base).base + BitVec.ofNat 64 (8 * i))) 4 := by
  have args := c.setup_pointers
  obtain ⟨_, _, src, dst⟩ := c.copy_addresses
  have exactCopy := initialized_words (oneCopyInput c.cpu) (src.symm ▸ c.oneExtent)
    (dst.symm ▸ c.slice_valid 48 32 (by decide))
    (by rw [src, dst]; exact fun p hit => c.stackOne p ⟨c.inside_stack 48 32 (by decide) p hit.2, hit.1⟩)
  have mem : (oneCopyInput c.cpu).mem = (baseCopied c.cpu).mem :=
    accumulator_cursors_memory (baseCopied c.cpu) (copy_effect _ args.copiesLive).live
  have finalMem : (initialized c.cpu).mem = (oneCopied c.cpu).mem :=
    index_instruction_memory _ ((inserted_live _).trans args.oneLive)
  rw [finalMem]
  change byteView (oneCopied c.cpu).mem = _ at exactCopy
  rw [mem, args.oneSrc, args.oneDst] at exactCopy
  exact exactCopy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem Invocation.prefix_memory {base : Val} (c : Invocation base) (p : Val)
    (outsideInverse : ¬(inverseSaved c.cpu).Contains p)
    (outsideLink : ¬(powerLink c.cpu).Contains p)
    (outsideInner : ¬(innerSaves c.cpu).Contains p) :
    (byteView (savedPowerFrame c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  obtain ⟨outerBase, innerBase⟩ := c.saved_area_bases
  have outsideO := caller_outside_delta _ (c.slice_valid 184 48 (by decide)) p outsideInverse
  have outsideI := caller_outside_delta _ (c.slice_valid 120 48 (by decide)) p outsideInner
  have outsideL := caller_outside_delta _ (c.slice_valid 168 8 (by decide)) p outsideLink
  change 48 ≤ (p - (inverseSaved c.cpu).base).toNat at outsideO
  change 48 ≤ (p - (powerSaved c.cpu).base).toNat at outsideI
  change 8 ≤ (p - ((totalStack c.cpu).base + 168#64)).toNat at outsideL
  have inner : (byteView (savedPowerFrame c.cpu).mem).cells p = (byteView (entersPower c.cpu).mem).cells p := by
    apply same_cell_of_read
    exact frame_saved_outside HmacRoutine.entry (entersPower c.cpu) p (innerBase.symm ▸ outsideI)
  have outer : (byteView (framed c.cpu).mem).cells p = (byteView c.cpu.mem).cells p :=
    same_cell_of_read (frame_saved_outside HmacRoutine.entry c.cpu p (outerBase.symm ▸ outsideO))
  have throughLink : (byteView (entersPower c.cpu).mem).cells p = (byteView (framed c.cpu).mem).cells p := by
    have afterCall := congrArg Cpu.mem c.enters_effect
    change (entersPower c.cpu).mem = _ at afterCall
    rw [afterCall, byteView_write64]
    exact write64_cells_outside _ _ _ _ outsideL
  exact inner.trans (throughLink.trans outer)

theorem Invocation.initial_memory {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(totalStack c.cpu).Contains p) :
    (byteView (initialized c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  have out (off len : Nat) (fits : off + len ≤ 232) :
      ¬(regionSlice (totalStack c.cpu) off len).Contains p :=
    fun hit => outside (c.inside_stack off len fits p hit)
  exact (copy32_frame (c.slice_valid 48 32 (by decide)) rfl c.one_copy_memory p (out 48 32 (by decide))).trans
    ((copy32_frame (c.slice_valid 80 32 (by decide)) rfl c.base_copy_memory p (out 80 32 (by decide))).trans
      (c.prefix_memory p (out 184 48 (by decide)) (out 168 8 (by decide)) (out 120 48 (by decide))))

theorem Invocation.initial_values {base : Val} (c : Invocation base) :
    readLimbs (initialized c.cpu).mem (accumulatorSlot c.cpu).base = oneWords ∧
      readLimbs (initialized c.cpu).mem (copySlot c.cpu).base = readLimbs c.cpu.mem (inputArea c.cpu).base := by
  have out (r : Region) (apart : (totalStack c.cpu).Disjoint r) (off len : Nat)
      (fits : off + len ≤ 232) (p : Val) (hit : r.Contains p) :
      ¬(regionSlice (totalStack c.cpu) off len).Contains p :=
    fun h => apart p ⟨c.inside_stack off len fits p h, hit⟩
  have copiedOne := copy32_value c.one_copy_memory
  have literal : readLimbs (baseCopied c.cpu).mem (linkedOne base).base = readLimbs c.cpu.mem (linkedOne base).base := by
    apply block_agrees _ c.oneExtent (by change 32 ≤ 32; decide)
    intro p h
    have apart := out _ c.stackOne
    exact (copy32_frame (c.slice_valid 80 32 (by decide)) rfl c.base_copy_memory p (apart 80 32 (by decide) p h)).trans
      (c.prefix_memory p (apart 184 48 (by decide) p h) (apart 168 8 (by decide) p h) (apart 120 48 (by decide) p h))
  refine ⟨copiedOne.trans (literal.trans c.oneMatch), ?_⟩
  have src : readLimbs (savedPowerFrame c.cpu).mem (inputArea c.cpu).base =
      readLimbs c.cpu.mem (inputArea c.cpu).base := by
    apply block_agrees _ c.inputExtent (by change 32 ≤ 32; decide)
    intro p h
    have apart := out _ c.stackInput
    exact c.prefix_memory p (apart 184 48 (by decide) p h) (apart 168 8 (by decide) p h) (apart 120 48 (by decide) p h)
  have held : readLimbs (initialized c.cpu).mem (copySlot c.cpu).base =
      readLimbs (baseCopied c.cpu).mem (copySlot c.cpu).base := by
    apply block_agrees _ (c.slice_valid 80 32 (by decide)) (by change 32 ≤ 32; decide)
    intro p h
    exact copy32_frame (c.slice_valid 48 32 (by decide)) rfl c.one_copy_memory p
      (fun seen => c.slice_disjoint 48 32 80 32 (by decide) (by decide) (Or.inl (by decide)) p ⟨seen, h⟩)
  exact held.trans ((copy32_value c.base_copy_memory).trans src)

end Crypto.Kzg.FrInverse.X86_64
