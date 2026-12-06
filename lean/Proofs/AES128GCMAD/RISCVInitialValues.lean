import Proofs.AES128GCMAD.RISCVInitialMemory
import Proofs.AES128GCMAD.RISCVInitialGeometry
import Proofs.AES128GCMAE.ARMCounterLayout

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack wrapperSavedMemory)
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell read8_write8)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.AES128CTR (schedulePlanes)
open Crypto.AES128CTR.RISCV64 (readPlanesAt mixLaneAddress encrypt4Keys runDecoded)
open Crypto.AES128GCMAE.ARM64 (blockAt stored_triplet_byte iv_words counter_words initial_counter_reference)
open Crypto.Reference (gcmJ0)
open EthLib.Cryptography.Aes (Block inc)

theorem workspace_offset {base : Addr} (call : Invocation base) (off len i : Nat)
    (fit : off + len ≤ 928) (inside : i < len) :
    (workSlot call.cpu off len).Contains (wrapperStack call.cpu + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
  caller_region_contains_offset _ (work_slot_geometry call off len fit).1 i inside

theorem block_at_congr (m n : Arm64.Memory) (p : Addr)
    (same : ∀ i : Fin 16, m.cells (p + BitVec.ofNat 64 i.val) = n.cells (p + BitVec.ofNat 64 i.val)) :
    blockAt m p = blockAt n p := by
  apply Vector.ext
  intro i fit
  simp only [blockAt, Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (same ⟨i, fit⟩))

theorem NativePath.iv_encoding {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (i : Fin 12) :
    s.mem.read8 (call.cpu.reg 11#5 + BitVec.ofNat 64 i.val) = call.iv[i].toBitVec := by
  let p := call.cpu.reg 11#5 + BitVec.ofNat 64 i.val
  have inside : (ivBuffer call.cpu).Contains p := caller_region_contains_offset _ call.ivAccess.valid i i.isLt
  have readonly : ((call.cpu.mem.perm p).w && !(call.cpu.mem.perm p).x) = false := by
    apply Bool.eq_false_iff.mpr
    intro write
    exact call.separate p (call.permissions.write p write) (.inr (.inl inside))
  exact (read8_of_cell p (path.keeps_unwritable p readonly)).trans (call.ivEncoding i)

private theorem cleared_iv {base : Addr} (call : Invocation base) {entry s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (expanded : ExpansionResult call entry s) (i : Fin 12) :
    (clearedMem s).read8 (s.reg 18#5 + BitVec.ofNat 64 i.val) = call.iv[i].toBitVec := by
  rw [expanded.work.arguments.nonce]
  have inside := caller_region_contains_offset _ call.ivAccess.valid i i.isLt
  have outside : ¬(workSlot call.cpu 704 64).Contains (call.cpu.reg 11#5 + BitVec.ofNat 64 i.val) := by
    intro hit
    exact call.separate _ (.inl ((work_slot_geometry call 704 64 (by decide)).2 _ hit)) (.inr (.inl inside))
  exact (read8_of_cell _ (cleared_memory_frame call expanded.stack _ outside)).trans (path.iv_encoding call i)

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2200000 in
theorem initialized_schedule {base : Addr} (call : Invocation base) {entry s : CPU}
    (expanded : ExpansionResult call entry s) (r : Fin 11) :
    encrypt4Keys (runDecoded initialArgs s) r = schedulePlanes call.key r := by
  have placed := initial_arguments_effect s
  rw [show encrypt4Keys (runDecoded initialArgs s) r =
    readPlanesAt (runDecoded initialArgs s) ((runDecoded initialArgs s).reg 10#5 + BitVec.ofNat 64 (64 * r.val)) from rfl,
    placed.schedule, expanded.stack, ← expanded.schedule r]
  funext i
  unfold readPlanesAt
  apply read64_eq_of_cells
  intro j
  rw [placed.memory]
  apply initial_memory_frame call expanded.stack
  intro hit
  apply workspace_disjoint call 0 704 704 112 (by decide) (by decide) _
  refine ⟨?_, hit⟩
  have bounded : 64 * r.val + 8 * i.val + j.val < 704 := by
    have := r.isLt
    have := i.isLt
    have := j.isLt
    omega
  have cell := workspace_offset call 0 704 (64 * r.val + 8 * i.val + j.val) (by decide) bounded
  simpa only [mixLaneAddress, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.add_zero] using cell

private theorem block_after_store {base : Addr} (call : Invocation base) (m : Arm64.Memory)
    (off dest : Nat) (width : Arm64.MemWidth) (safe : off + 16 ≤ 928) (endStore : dest + width.bytes ≤ 928)
    (apart : off + 16 ≤ dest ∨ dest + width.bytes ≤ off) (value : Addr) :
    blockAt (m.writeSized width (wrapperStack call.cpu + BitVec.ofNat 64 dest) value)
      (wrapperStack call.cpu + BitVec.ofNat 64 off) = blockAt m (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  apply block_at_congr
  intro i
  apply workspace_store_keep call dest width.bytes dest width (Nat.le_refl _) (Nat.le_refl _) endStore
  have here := workspace_offset call off 16 i safe i.isLt
  intro hit
  exact apart.elim
    (fun order => workspace_disjoint call off 16 dest width.bytes order endStore _ ⟨here, hit⟩)
    (fun order => workspace_disjoint call dest width.bytes off 16 order safe _ ⟨hit, here⟩)

private theorem block_after_word {base : Addr} (call : Invocation base) (m : Arm64.Memory) (off dest : Nat)
    (a : off + 16 ≤ 928) (b : dest + 8 ≤ 928) (apart : off + 16 ≤ dest ∨ dest + 8 ≤ off) (value : Addr) :
    blockAt (m.write64 (wrapperStack call.cpu + BitVec.ofNat 64 dest) value)
      (wrapperStack call.cpu + BitVec.ofNat 64 off) = blockAt m (wrapperStack call.cpu + BitVec.ofNat 64 off) :=
  block_after_store call m off dest .X64 a b apart value

private theorem block_after_half {base : Addr} (call : Invocation base) (m : Arm64.Memory) (off dest : Nat)
    (a : off + 16 ≤ 928) (b : dest + 4 ≤ 928) (apart : off + 16 ≤ dest ∨ dest + 4 ≤ off) (value : BitVec 32) :
    blockAt (m.write32 (wrapperStack call.cpu + BitVec.ofNat 64 dest) value)
      (wrapperStack call.cpu + BitVec.ofNat 64 off) = blockAt m (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  simpa only [Arm64.Memory.writeSized, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] using
    block_after_store call m off dest .W32 a b apart (value.zeroExtend 64)

private theorem zero_block (m : Arm64.Memory) (p : Addr) :
    blockAt ((m.write64 p 0).write64 (p + 8#64) 0) p = Vector.replicate 16 (0 : UInt8) := by
  have bytes (i : Fin 16) : (blockAt ((m.write64 p 0).write64 (p + 8#64) 0) p)[i.val] = 0 := by
    fin_cases i <;> simp (config := {decide := true}) [blockAt, Arm64.Memory.write64, read8_write8,
      BitVec.add_assoc, BitVec.reduceAdd]
  apply Vector.ext
  intro i bound
  simpa only [Vector.getElem_replicate] using bytes ⟨i, bound⟩

private theorem iv_block {base : Addr} (call : Invocation base) {entry s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (expanded : ExpansionResult call entry s) (m : Arm64.Memory) (p : Addr) :
    blockAt (storeIv m p ((clearedMem s).read64 (s.reg 18#5)) ((clearedMem s).read32 (s.reg 18#5 + 8#64))
      0x01000000#32) p = gcmJ0 call.iv := by
  apply Vector.ext
  intro i fit
  simp only [blockAt, Vector.getElem_ofFn, storeIv]
  rw [stored_triplet_byte m p _ _ _ ⟨i, fit⟩, iv_words _ _ _ (cleared_iv call path expanded) ⟨i, fit⟩]

private theorem incremented_iv_block {base : Addr} (call : Invocation base) {entry s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (expanded : ExpansionResult call entry s) (m : Arm64.Memory) (p : Addr) :
    blockAt (storeIv m p ((clearedMem s).read64 (s.reg 18#5)) ((clearedMem s).read32 (s.reg 18#5 + 8#64))
      0x02000000#32) p = inc 32 (gcmJ0 call.iv) := by
  rw [← initial_counter_reference]
  apply Vector.ext
  intro i fit
  simp only [blockAt, Vector.getElem_ofFn, storeIv]
  rw [stored_triplet_byte m p _ _ _ ⟨i, fit⟩, counter_words _ _ _ (cleared_iv call path expanded) ⟨i, fit⟩]

attribute [local irreducible] Arm64.Memory.read64 Arm64.Memory.read32 Arm64.Memory.write64 Arm64.Memory.write32 clearedMem

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2200000 in
theorem initialized_j0 {base : Addr} (call : Invocation base) {entry s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (expanded : ExpansionResult call entry s) :
    blockAt (runDecoded initialArgs s).mem (wrapperStack call.cpu + 720#64) = gcmJ0 call.iv := by
  rw [(initial_arguments_effect s).memory]
  simp only [initialMemory, expanded.stack]
  rw [block_after_word call _ 720 776 (by decide) (by decide) (by decide),
    block_after_word call _ 720 768 (by decide) (by decide) (by decide)]
  unfold storeIv
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [block_after_half call _ 720 812 (by decide) (by decide) (by decide),
    block_after_half call _ 720 808 (by decide) (by decide) (by decide),
    block_after_word call _ 720 800 (by decide) (by decide) (by decide)]
  simpa only [storeIv, BitVec.add_assoc, BitVec.reduceAdd] using
    iv_block call path expanded (clearedMem s) (wrapperStack call.cpu + 720#64)

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2200000 in
theorem initialized_counter {base : Addr} (call : Invocation base) {entry s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (expanded : ExpansionResult call entry s) :
    blockAt (runDecoded initialArgs s).mem (wrapperStack call.cpu + 800#64) = inc 32 (gcmJ0 call.iv) := by
  rw [(initial_arguments_effect s).memory]
  simp only [initialMemory, expanded.stack]
  rw [block_after_word call _ 800 776 (by decide) (by decide) (by decide),
    block_after_word call _ 800 768 (by decide) (by decide) (by decide)]
  exact incremented_iv_block call path expanded _ _

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2200000 in
theorem initialized_accumulator {base : Addr} (call : Invocation base) {entry s : CPU}
    (expanded : ExpansionResult call entry s) :
    blockAt (runDecoded initialArgs s).mem (wrapperStack call.cpu + 768#64) = Vector.replicate 16 (0 : UInt8) := by
  rw [(initial_arguments_effect s).memory]
  simp only [initialMemory, expanded.stack]
  let p := wrapperStack call.cpu
  let h := (clearedMem s).read64 (s.reg 18#5)
  let l := (clearedMem s).read32 (s.reg 18#5 + 8#64)
  let nonce := storeIv (clearedMem s) (p + 720#64) h l 0x01000000#32
  let counter := storeIv nonce (p + 800#64) h l 0x02000000#32
  simpa only [p, BitVec.add_assoc, BitVec.reduceAdd] using zero_block counter (p + 768#64)

private theorem later_zeros {base : Addr} (call : Invocation base) (indices : List Nat) (m : Arm64.Memory)
    (after : ∀ i ∈ indices, 2 ≤ i ∧ i < 8) :
    blockAt (indices.foldl (fun mem i => mem.write64 (wrapperStack call.cpu + BitVec.ofNat 64 (704 + 8 * i)) 0) m)
      (wrapperStack call.cpu + 704#64) = blockAt m (wrapperStack call.cpu + 704#64) := by
  induction indices generalizing m with
  | nil => rfl
  | cons i more ih =>
    obtain ⟨started, ended⟩ := after i List.mem_cons_self
    exact (ih _ (fun j h => after j (List.mem_cons_of_mem _ h))).trans
      (block_after_word call m 704 (704 + 8 * i) (by decide) (by omega) (.inl (by omega)) 0)

private theorem clear_split (s : CPU) :
    clearedMem s =
      ([2, 3, 4, 5, 6, 7] : List Nat).foldl
        (fun m i => m.write64 (s.reg 2#5 + BitVec.ofNat 64 (704 + 8 * i)) 0)
        ((s.mem.write64 (s.reg 2#5 + 704#64) 0).write64 (s.reg 2#5 + 712#64) 0) := by
  unfold clearedMem
  rw [show List.range 8 = [0, 1] ++ [2, 3, 4, 5, 6, 7] by decide +kernel, List.foldl_append]
  rfl

private theorem cleared_first_block {base : Addr} (call : Invocation base) {s : CPU} (stack : s.reg 2#5 = wrapperStack call.cpu) :
    blockAt (clearedMem s) (wrapperStack call.cpu + 704#64) = Vector.replicate 16 (0 : UInt8) := by
  let p := wrapperStack call.cpu + 704#64
  let first := (s.mem.write64 p 0).write64 (wrapperStack call.cpu + 712#64) 0
  have check : ∀ i ∈ ([2, 3, 4, 5, 6, 7] : List Nat), 2 ≤ i ∧ i < 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have zero : blockAt first p = Vector.replicate 16 (0 : UInt8) := by
    simpa only [first, p, BitVec.add_assoc, BitVec.reduceAdd] using zero_block s.mem p
  rw [clear_split, stack]
  exact (later_zeros call _ first check).trans zero

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2200000 in
theorem initialized_zero {base : Addr} (call : Invocation base) {entry s : CPU}
    (expanded : ExpansionResult call entry s) :
    blockAt (runDecoded initialArgs s).mem (wrapperStack call.cpu + 704#64) = Vector.replicate 16 (0 : UInt8) := by
  rw [(initial_arguments_effect s).memory]
  simp only [initialMemory, expanded.stack, storeIv, BitVec.add_assoc, BitVec.reduceAdd]
  rw [block_after_word call _ 704 776 (by decide) (by decide) (by decide),
    block_after_word call _ 704 768 (by decide) (by decide) (by decide),
    block_after_half call _ 704 812 (by decide) (by decide) (by decide),
    block_after_half call _ 704 808 (by decide) (by decide) (by decide),
    block_after_word call _ 704 800 (by decide) (by decide) (by decide),
    block_after_half call _ 704 732 (by decide) (by decide) (by decide),
    block_after_half call _ 704 728 (by decide) (by decide) (by decide),
    block_after_word call _ 704 720 (by decide) (by decide) (by decide)]
  exact cleared_first_block call expanded.stack

end Crypto.AES128GCMAD.RISCV64
