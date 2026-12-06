import Proofs.AES128GCMAD.RISCVInitialGrants
import Proofs.AES128GCMAD.RISCVInitialCipher
import Proofs.AES128GCMAD.RISCVInitialValues
import Proofs.AES128GCMAE.RISCVEncryptValues

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.AES128CTR (blockInWords blockInPlanes schedulePlanes_block)
open Crypto.AES128CTR.RISCV64 (readPlanesAt mixLaneAddress encrypt4Keys encryptEvents executeEncrypt4 encrypt4Budget
  expandStackRegion expandScheduleRegion runDecoded observations observations_length)
open Crypto.AES128GCMAE.RISCV64 (wrapperStack wrapperPC wrapperSavedMemory block_words)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.Reference (aes128Expand gcmJ0)
open EthLib.Cryptography.Aes (cipher inc roundKey)
open EthLib.Base.ByteOrder (toBE)

def workingRegion (s : CPU) : Region := regionSlice (callStack s) 0 1488

theorem outside_work {base : Addr} (call : Invocation base) (p : Addr) (away : ¬(workingRegion call.cpu).Contains p)
    (off len : Nat) (fit : off + len ≤ 1488) : ¬(regionSlice (callStack call.cpu) off len).Contains p := by
  intro hit
  exact away (regionSlice_subset _ _ _ _ _ call.stackAccess.valid (by omega) fit
    (by change 0 + 1488 ≤ 1600; decide) p hit)

theorem outside_work_slot {base : Addr} (call : Invocation base) (p : Addr)
    (away : ¬(workingRegion call.cpu).Contains p) (off len : Nat) (fit : off + len ≤ 816) :
    ¬(workSlot call.cpu off len).Contains p := by
  rw [work_slot_position]
  exact outside_work call p away _ len (by omega)

private theorem initial_cipher_cell {base : Addr} (call : Invocation base) {s out : CPU}
    (placed : PlacedInitialCipher call s) (correct : InitialCipherResult call s out) (off len : Nat)
    (layout : off + len ≤ 704 ∨ 768 ≤ off) (fit : off + len ≤ 928) (p : Addr)
    (inside : (workSlot call.cpu off len).Contains p) : out.mem.cells p = s.mem.cells p := by
  obtain ⟨stack, data, _⟩ := first_cipher_regions call placed
  rw [work_slot_position] at inside
  apply correct.frame p
  · rw [stack]
    exact fun hit => regionSlices_disjoint _ 240 432 (672 + off) len call.stackAccess.valid
      (by omega) (by change 672 + off + len ≤ 1600; omega) p ⟨hit, inside⟩
  · rw [data]
    exact fun hit => layout.elim
      (fun lower => regionSlices_disjoint _ (672 + off) len 1376 64 call.stackAccess.valid
        (by omega) (by change 1376 + 64 ≤ 1600; decide) p ⟨inside, hit⟩)
      (fun upper => regionSlices_disjoint _ 1376 64 (672 + off) len call.stackAccess.valid
        (by omega) (by change 672 + off + len ≤ 1600; omega) p ⟨hit, inside⟩)

private theorem initial_cipher_keeps_block {base : Addr} (call : Invocation base) {s out : CPU}
    (placed : PlacedInitialCipher call s) (correct : InitialCipherResult call s out) (off : Nat)
    (after : 768 ≤ off) (fit : off + 16 ≤ 928) :
    blockAt out.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  apply block_at_congr
  intro i
  exact initial_cipher_cell call placed correct off 16 (.inr after) fit _ (workspace_offset call off 16 i.val fit i.isLt)

structure FirstMaterial {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  pc : out.pc = wrapperPC base 0xd2
  stack : out.reg 2#5 = wrapperStack call.cpu
  work : WorkRegisters call out
  h : blockAt out.mem (wrapperStack call.cpu + 704#64) = cipher 10 (aes128Expand call.key) (toBE 16 0)
  mask : blockAt out.mem (wrapperStack call.cpu + 720#64) = cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)
  accum : blockAt out.mem (wrapperStack call.cpu + 768#64) = toBE 16 0
  counter : blockAt out.mem (wrapperStack call.cpu + 800#64) = inc 32 (gcmJ0 call.iv)
  keys : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (readPlanesAt out (wrapperStack call.cpu + BitVec.ofNat 64 (64 * r.val))) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega)
  frame : ∀ p, ¬(workingRegion call.cpu).Contains p → out.mem.cells p = (wrapperSavedMemory call.cpu).cells p

structure FirstMaterialTrace {base : Addr} (call : Invocation base) (expanded : CPU) (events : List (List Access)) : Prop where
  phases : ∃ (before : CPU) (prior : List (List Access)), NativePath call call.cpu prior before ∧ PlacedInitialCipher call before ∧
    before = runDecoded initialArgs expanded ∧ events = observations initialArgs expanded ++ encryptEvents before

attribute [local irreducible] runDecoded executeEncrypt4 encryptEvents

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4800000 in
theorem first_material {base : Addr} (call : Invocation base) {entry expanded : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior expanded) (placedExpand : PlacedExpansion call entry)
    (expandedKeys : ExpansionResult call entry expanded) :
    ∃ out events, NativePath call expanded events out ∧ FirstMaterial call out ∧
      events.length ≤ 26 + encrypt4Budget ∧ FirstMaterialTrace call expanded events := by
  let first := runDecoded initialArgs expanded
  let out := executeEncrypt4 first
  have initialized := initialize_native call path expandedKeys
  have ready := place_initial_cipher call expandedKeys
  have into := path.append (.wrapper initialized (call.permissions.preserved path.keeps_permission) (.done _))
  have keys (r : Fin 11) (b : Fin 4) : blockInPlanes (encrypt4Keys first r) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega) := by
    change blockInPlanes (encrypt4Keys (runDecoded initialArgs expanded) r) b = _
    rw [initialized_schedule call expandedKeys r]
    exact schedulePlanes_block call.key r b
  obtain ⟨ciphered, cost, correct⟩ := initial_encrypt4 call into ready keys
  have native := NativePath.wrapper initialized (call.permissions.preserved path.keeps_permission)
    (NativePath.aes ciphered (call.permissions.preserved into.keeps_permission) (into.keeps_cipher call)
      (fun r => into.keeps_placement (call.cipherPlacement r)) (.done _))
  have h := correct.blocks 0
  have mask := correct.blocks 1
  rw [block_words, block_words] at h mask
  have zeros : Vector.replicate 16 (0 : UInt8) = toBE 16 0 := by decide +kernel
  refine ⟨out, _, ?_, ⟨correct.returns, correct.stack, correct.work, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    ⟨first, _, into, ready, rfl, rfl⟩⟩
  · simpa only [List.append_nil] using native
  · simpa only [show (0 : Fin 4).val = 0 from rfl, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
      initialized_zero call expandedKeys, zeros] using h
  · simpa only [show (1 : Fin 4).val = 1 from rfl, Nat.mul_one, BitVec.ofNat_eq_ofNat, BitVec.add_assoc,
      BitVec.reduceAdd, initialized_j0 call path expandedKeys] using mask
  · exact (initial_cipher_keeps_block call ready correct 768 (by decide) (by decide)).trans
      ((initialized_accumulator call expandedKeys).trans zeros)
  · exact (initial_cipher_keeps_block call ready correct 800 (by decide) (by decide)).trans
      (initialized_counter call path expandedKeys)
  · intro r b
    have stable : readPlanesAt out (wrapperStack call.cpu + BitVec.ofNat 64 (64 * r.val)) = encrypt4Keys first r := by
      change readPlanesAt out _ = readPlanesAt first (first.reg 10#5 + BitVec.ofNat 64 (64 * r.val))
      rw [ready.keys]
      funext i
      unfold readPlanesAt
      apply read64_eq_of_cells
      intro j
      apply initial_cipher_cell call ready correct 0 704 (by decide) (by decide)
      have bounded : 64 * r.val + 8 * i.val + j.val < 704 := by have := r.isLt; have := i.isLt; have := j.isLt; omega
      have cell := workspace_offset call 0 704 (64 * r.val + 8 * i.val + j.val) (by decide) bounded
      simpa only [mixLaneAddress, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero] using cell
    rw [stable]
    exact keys r b
  · intro p away
    obtain ⟨stack, data, _⟩ := first_cipher_regions call ready
    have kept := correct.frame p (by rw [stack]; exact outside_work call p away 240 432 (by decide))
      (by rw [data]; exact outside_work call p away 1376 64 (by decide))
    have prior := expandedKeys.frame p (by rw [expansion_stack_region call placedExpand]; exact outside_work call p away 0 672 (by decide))
      (by rw [expansion_schedule_region call placedExpand]; exact outside_work call p away 672 704 (by decide))
    rw [show first.mem = _ from (initial_arguments_effect expanded).memory] at kept
    exact kept.trans ((initial_memory_frame call expandedKeys.stack p
      (outside_work_slot call p away 704 112 (by decide))).trans (prior.trans (congrArg (fun m : Arm64.Memory => m.cells p) placedExpand.memory)))
  · rw [List.length_append, observations_length]
    have size : initialArgs.length = 26 := by decide +kernel
    rw [size]
    exact Nat.add_le_add_left cost _

end Crypto.AES128GCMAD.RISCV64
