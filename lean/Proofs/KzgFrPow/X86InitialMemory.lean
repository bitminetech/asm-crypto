import Proofs.KzgFrPow.X86PowerPrefix
import Proofs.KzgFrInverse.X86InitialMemory

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.Kzg.FrInverse.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (HmacRoutine enteredFrame frame_saved_word frame_saved_outside savedBase savedOffset)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64 savedReg)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.BlsG1Neg (copyRegion)

theorem Invocation.inside_stack {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (off bytes : Nat)
    (fits : off + bytes ≤ 168) :
    ∀ p, (regionSlice (totalStack c.cpu) off bytes).Contains p → (totalStack c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stack_extent fits

theorem Invocation.slice_valid {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (off bytes : Nat)
    (fits : off + bytes ≤ 168) : (regionSlice (totalStack c.cpu) off bytes).Valid :=
  regionSlice_valid _ _ _ c.stack_extent fits

theorem Invocation.slice_disjoint {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (off bytes start length : Nat)
    (l : off + bytes ≤ 168) (r : start + length ≤ 168) (apart : off + bytes ≤ start ∨ start + length ≤ off) :
    (regionSlice (totalStack c.cpu) off bytes).Disjoint (regionSlice (totalStack c.cpu) start length) := by
  rcases apart with low | high
  · exact regionSlices_disjoint (totalStack c.cpu) off bytes start length c.stack_extent low r
  · intro p seen
    exact regionSlices_disjoint (totalStack c.cpu) start length off bytes c.stack_extent high l p ⟨seen.2, seen.1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem Invocation.base_copy_memory {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    byteView (baseCopied c.cpu).mem = writeWords (byteView (savedPowerFrame c.cpu).mem) (copySlot c.cpu).base
      (fun i => (byteView (savedPowerFrame c.cpu).mem).read64 ((inputArea c.cpu).base + BitVec.ofNat 64 (8 * i))) 4 := by
  have args := setup_pointers c.pc c.live
  have src := args.src
  have dst := args.dst
  have exactCopy := copy_memory (baseCopyInput c.cpu) args.copiesLive
    (src.symm ▸ c.inputExtent) (dst.symm ▸ c.slice_valid 80 32 (by decide))
    (by rw [src, dst]; exact fun p hit => c.stackInput p ⟨c.inside_stack 80 32 (by decide) p hit.2, hit.1⟩)
  have mem : (baseCopyInput c.cpu).mem = (savedPowerFrame c.cpu).mem :=
    input_cursors_memory (savedPowerFrame c.cpu) args.frameLive
  change byteView (baseCopied c.cpu).mem = _ at exactCopy
  rw [mem, args.src, args.dst] at exactCopy
  exact exactCopy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem Invocation.one_copy_memory {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    byteView (initialized c.cpu).mem = writeWords (byteView (baseCopied c.cpu).mem) (accumulatorSlot c.cpu).base
      (fun i => (byteView (baseCopied c.cpu).mem).read64 ((linkedOne base).base + BitVec.ofNat 64 (8 * i))) 4 := by
  have args := setup_pointers c.pc c.live
  have src := args.oneSrc
  have dst := args.oneDst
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
theorem Invocation.prefix_memory {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Val)
    (outsideInner : ¬(innerSaves c.cpu).Contains p) :
    (byteView (savedPowerFrame c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  have outsideI := caller_outside_delta _ (c.slice_valid 120 48 (by decide)) p outsideInner
  have saved : (innerSaves c.cpu).base = savedBase c.cpu := by
    change c.cpu.regs.get .rsp - 168#64 + 120#64 = c.cpu.regs.get .rsp - 48#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  change 48 ≤ (p - (innerSaves c.cpu).base).toNat at outsideI
  exact same_cell_of_read (frame_saved_outside HmacRoutine.entry c.cpu p (saved ▸ outsideI))

theorem Invocation.initial_memory {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Val)
    (outside : ¬(totalStack c.cpu).Contains p) :
    (byteView (initialized c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  have out (off len : Nat) (fits : off + len ≤ 168) :
      ¬(regionSlice (totalStack c.cpu) off len).Contains p :=
    fun hit => outside (c.inside_stack off len fits p hit)
  exact (copy32_frame (c.slice_valid 48 32 (by decide)) rfl c.one_copy_memory p (out 48 32 (by decide))).trans
    ((copy32_frame (c.slice_valid 80 32 (by decide)) rfl c.base_copy_memory p (out 80 32 (by decide))).trans
      (c.prefix_memory p (out 120 48 (by decide))))

theorem Invocation.initial_values {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    readLimbs (initialized c.cpu).mem (accumulatorSlot c.cpu).base = oneWords ∧
      readLimbs (initialized c.cpu).mem (copySlot c.cpu).base = readLimbs c.cpu.mem (inputArea c.cpu).base := by
  have out (r : Region) (apart : (totalStack c.cpu).Disjoint r) (off len : Nat)
      (fits : off + len ≤ 168) (p : Val) (hit : r.Contains p) :
      ¬(regionSlice (totalStack c.cpu) off len).Contains p :=
    fun h => apart p ⟨c.inside_stack off len fits p h, hit⟩
  have copiedOne := copy32_value c.one_copy_memory
  have literal : readLimbs (baseCopied c.cpu).mem (linkedOne base).base = readLimbs c.cpu.mem (linkedOne base).base := by
    apply block_agrees _ c.oneExtent (by change 32 ≤ 32; decide)
    intro p h
    have apart := out _ c.stackOne
    exact (copy32_frame (c.slice_valid 80 32 (by decide)) rfl c.base_copy_memory p (apart 80 32 (by decide) p h)).trans
      (c.prefix_memory p (apart 120 48 (by decide) p h))
  refine ⟨copiedOne.trans (literal.trans c.oneMatch), ?_⟩
  have src : readLimbs (savedPowerFrame c.cpu).mem (inputArea c.cpu).base =
      readLimbs c.cpu.mem (inputArea c.cpu).base := by
    apply block_agrees _ c.inputExtent (by change 32 ≤ 32; decide)
    intro p h
    have apart := out _ c.stackInput
    exact c.prefix_memory p (apart 120 48 (by decide) p h)
  have held : readLimbs (initialized c.cpu).mem (copySlot c.cpu).base =
      readLimbs (baseCopied c.cpu).mem (copySlot c.cpu).base := by
    apply block_agrees _ (c.slice_valid 80 32 (by decide)) (by change 32 ≤ 32; decide)
    intro p h
    exact copy32_frame (c.slice_valid 48 32 (by decide)) rfl c.one_copy_memory p
      (fun seen => c.slice_disjoint 48 32 80 32 (by decide) (by decide) (Or.inl (by decide)) p ⟨seen, h⟩)
  exact held.trans ((copy32_value c.base_copy_memory).trans src)

end Crypto.Kzg.FrPow.X86_64
