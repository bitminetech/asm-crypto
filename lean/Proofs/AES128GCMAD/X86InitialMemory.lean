import Proofs.AES128GCMAD.X86InitialReplay
import Proofs.AES128GCMAE.X86ByteLayout

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.AES128GCMAE.X86_64 (wrapperStack wrapperPC callStack workspace_address clearedBlocks nonceMemory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset regionSlices_disjoint)
open Crypto.X86_64 (MemoryEffect)
open Crypto.AES128CTR (blockInPlanes schedulePlanes_block)
open Crypto.AES128CTR.X86_64 (encrypt4Keys encryptReadPlanes laneAddress)
open Crypto.Reference (aes128Expand)
open EthLib.Cryptography.Aes (roundKey)

def workSlot (workspace : Val) (off width : Nat) : Region := ⟨workspace + BitVec.ofNat 64 off, width⟩

theorem workspace_slot_eq (s : Cpu) (off width : Nat) :
    workSlot (wrapperStack s) off width = regionSlice (callStack s) (664 + off) width := by
  simp only [workSlot, regionSlice, workspace_address, BitVec.add_assoc, BitVec.ofNat_add]

theorem workspace_disjoint {base : Val} (call : Invocation base) (left n right m : Nat)
    (ordered : left + n ≤ right) (within : right + m ≤ 824) :
    (workSlot (wrapperStack call.cpu) left n).Disjoint (workSlot (wrapperStack call.cpu) right m) := by
  rw [workspace_slot_eq, workspace_slot_eq]
  apply regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid
  · omega
  · change 664 + right + m ≤ 1536
    omega

theorem workspace_store_keep {base : Val} (call : Invocation base) (lower count off : Nat) (size : Size)
    (ordered : lower ≤ off) (fit : off + size.bytes ≤ lower + count) (workspace : lower + count ≤ 824)
    {p : Val} (outside : ¬(workSlot (wrapperStack call.cpu) lower count).Contains p) (m : Mem) (value : Val) :
    (m.writeSize size (wrapperStack call.cpu + BitVec.ofNat 64 off) value).read p = m.read p := by
  apply MemoryEffect.frame (MemoryEffect.write size _ value)
  rintro ⟨i, fits, rfl⟩
  have here := caller_region_contains_offset (workSlot (wrapperStack call.cpu) off size.bytes)
    (workspace_region call off size.bytes (by omega)).1 i fits
  apply outside
  rw [workspace_slot_eq] at here ⊢
  exact regionSlice_subset (callStack call.cpu) (664 + off) size.bytes (664 + lower) count
    call.stackAccess.valid (by omega) (by omega)
    (by change 664 + lower + count ≤ 1536; omega) _ (by
      rw [← workspace_slot_eq] at here ⊢
      exact here)

private theorem clear_fold_keep (s : Cpu) (p : Val) (indices : List Nat)
    (safe : ∀ i ∈ indices, ∀ m : Mem,
      (m.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 (704 + 8 * i)) 0#64).read p = m.read p) :
    (indices.foldl (fun m i => m.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 (704 + 8 * i)) 0#64) s.mem).read p = s.mem.read p := by
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    let updated := {s with mem := s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 (704 + 8 * i)) 0#64}
    have after := ih updated (fun j h m => safe j (List.mem_cons_of_mem _ h) m)
    exact after.trans (safe i List.mem_cons_self _)

theorem cleared_frame {base : Val} (call : Invocation base) {s : Cpu} (stack : s.regs.get .rsp = wrapperStack call.cpu)
    (p : Val) (outside : ¬(workSlot (wrapperStack call.cpu) 704 64).Contains p) : (clearedBlocks s).read p = s.mem.read p := by
  apply clear_fold_keep
  intro i fit m
  have limit := List.mem_range.mp fit
  rw [stack]
  exact workspace_store_keep call 704 64 (704 + 8 * i) .q (by omega) (by change 704 + 8 * i + 8 ≤ 704 + 64; omega)
    (by decide) outside m 0#64

set_option maxRecDepth 10000 in
theorem initial_local_frame {base : Val} (call : Invocation base) {s : Cpu} (stack : s.regs.get .rsp = wrapperStack call.cpu)
    (p : Val) (outside : ¬(workSlot (wrapperStack call.cpu) 704 112).Contains p) : (initializedBlockMemory s).read p = s.mem.read p := by
  have keep (m : Mem) (off : Nat) (size : Size) (value : Val) (below : 704 ≤ off) (fits : off + size.bytes ≤ 816) :=
    workspace_store_keep call 704 112 off size below fits (by decide) outside m value
  have noClear : ¬(workSlot (wrapperStack call.cpu) 704 64).Contains p := by
    rw [workspace_slot_eq] at outside ⊢
    exact fun hit => outside (regionSlice_subset _ _ _ _ _ call.stackAccess.valid (by decide) (by decide)
      (by change 664 + 704 + 112 ≤ 1536; decide) _ hit)
  unfold initializedBlockMemory nonceMemory
  simp only [stack]
  rw [keep _ 776 .q _ (by decide) (by decide), keep _ 768 .q _ (by decide) (by decide),
    keep _ 812 .d _ (by decide) (by decide), keep _ 808 .d _ (by decide) (by decide), keep _ 800 .q _ (by decide) (by decide),
    keep _ 732 .d _ (by decide) (by decide), keep _ 728 .d _ (by decide) (by decide), keep _ 720 .q _ (by decide) (by decide)]
  exact cleared_frame call stack p noClear

set_option maxRecDepth 10000 in
theorem initialized_keys {base : Val} (call : Invocation base) {before s ready : Cpu}
    (expanded : ExpansionResult call before s) (entered : FirstEncryptionReady call s ready) (round : Fin 11) (block : Fin 4) :
    blockInPlanes (encrypt4Keys ready round) block = roundKey (Nr := 10) (aes128Expand call.key) round.val (by omega) := by
  have packed : encrypt4Keys ready round = encryptReadPlanes s (wrapperStack call.cpu + BitVec.ofNat 64 (64 * round.val)) := by
    rw [encrypt4Keys, entered.schedule]
    funext lane
    unfold encryptReadPlanes
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    let p := laneAddress (wrapperStack call.cpu + BitVec.ofNat 64 (64 * round.val)) lane + BitVec.ofNat 64 i
    have offset : 64 * round.val + 8 * lane.val + i < 704 := by
      have := round.isLt
      have := lane.isLt
      omega
    have region : (workSlot (wrapperStack call.cpu) 0 704).Contains p := by
      have located := caller_region_contains_offset _ (workspace_region call 0 704 (by decide)).1
        (64 * round.val + 8 * lane.val + i) offset
      simpa only [workSlot, p, laneAddress, BitVec.ofNat_add, BitVec.add_zero, BitVec.add_assoc] using located
    have outside : ¬(workSlot (wrapperStack call.cpu) 704 112).Contains p := fun hit =>
      workspace_disjoint call 0 704 704 112 (by decide) (by decide) p ⟨region, hit⟩
    have link : ¬(MemoryEffect.write .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x11d)).touches p := by
      rintro ⟨j, fits, slot⟩
      have writeSlot : wrapperStack call.cpu - 8#64 = (callStack call.cpu).base + 656#64 := by
        rw [workspace_address, show 664#64 = 656#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      have inReturn : (regionSlice (callStack call.cpu) 656 8).Contains p := by
        rw [slot, writeSlot]
        exact caller_region_contains_offset _ (stack_slot call 656 8 (by decide)).1 j fits
      rw [workspace_slot_eq] at region
      exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by decide : 656 + 8 ≤ 664)
        (by decide : 664 + 704 ≤ 1536) p ⟨inReturn, region⟩
    change ready.mem.read p = s.mem.read p
    rw [entered.memory]
    exact (MemoryEffect.frame _ _ _ link).trans (initial_local_frame call expanded.rsp p outside)
  rw [packed, expanded.blocks]
  exact schedulePlanes_block _ round block

end Crypto.AES128GCMAD.X86_64
