import Proofs.AES128GCMAD.X86InitialCipher
import Proofs.AES128GCMAD.X86InitialValues

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (Event MemoryEffect)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR (blockInWords blockInPlanes)
open Crypto.AES128CTR.X86_64 (encryptStackRegion encryptBufferRegion encrypt4Buffer encrypt4WorkTop encrypt4Keys
  encryptReadPlanes laneAddress expandStackRegion expandStack expandScheduleRegion executeExpand executeEncrypt4
  expandEvents encrypt4Events expandBudget encrypt4Budget)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperStack workspace_address callStack blockAt block_words initialEvents)
open Crypto.Reference (aes128Expand gcmJ0)
open EthLib.Cryptography.Aes (cipher inc roundKey)
open EthLib.Base.ByteOrder (toBE)

private theorem before_initial_cipher {base : Val} (call : Invocation base) {before s : Cpu}
    (entered : FirstEncryptionReady call before s) :
    encryptStackRegion s = regionSlice (callStack call.cpu) 240 424 ∧
    encryptBufferRegion s = regionSlice (callStack call.cpu) 1368 64 := by
  constructor
  · rw [encryptStackRegion, encrypt4WorkTop, Crypto.Poly1305.X86_64.callerStack, entered.rsp, workspace_address]
    simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · rw [encryptBufferRegion, encrypt4Buffer, entered.blocks, workspace_address, BitVec.add_assoc]
    rfl

private theorem first_cipher_keeps_block {base : Val} (call : Invocation base) {before s out : Cpu}
    (entered : FirstEncryptionReady call before s) (done : InitialCipherResult call s out)
    (off : Nat) (after : 768 ≤ off) (fits : off + 16 ≤ 824) :
    blockAt out.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  obtain ⟨stack, blocks⟩ := before_initial_cipher call entered
  apply block_at_congr
  intro i hi
  have inside := caller_region_contains_offset _ (workspace_region call off 16 fits).1 i hi
  change (workSlot (wrapperStack call.cpu) off 16).Contains _ at inside
  rw [workspace_slot_eq] at inside
  exact done.frame _ (fun hit =>
    regionSlices_disjoint _ 240 424 _ 16 call.stackAccess.valid (by omega)
      (by change 664 + off + 16 ≤ 1536; omega) _ ⟨stack ▸ hit, inside⟩)
    (fun hit => regionSlices_disjoint _ 1368 64 _ 16 call.stackAccess.valid (by omega)
      (by change 664 + off + 16 ≤ 1536; omega) _ ⟨blocks ▸ hit, inside⟩)

def workingRegion (s : Cpu) : Region := regionSlice (callStack s) 0 1488

theorem outside_work {base : Val} (call : Invocation base) (p : Val)
    (away : ¬(workingRegion call.cpu).Contains p) (off size : Nat) (fit : off + size ≤ 1488) :
    ¬(regionSlice (callStack call.cpu) off size).Contains p := by
  intro contained
  apply away
  exact Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ call.stackAccess.valid (by omega) fit
    (by change 0 + 1488 ≤ 1536; decide) _ contained

theorem link_frame {base : Val} (call : Invocation base) (m : Mem) (address : Val) (p : Val)
    (off : ¬(regionSlice (callStack call.cpu) 656 8).Contains p) :
    (m.writeSize .q (wrapperStack call.cpu - 8#64) address).read p = m.read p := by
  apply MemoryEffect.frame (MemoryEffect.write .q _ address)
  rintro ⟨i, width, pos⟩
  apply off
  have saved : wrapperStack call.cpu - 8#64 = (callStack call.cpu).base + 656#64 := by
    rw [workspace_address, show 664#64 = 656#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  rw [pos, saved]
  exact caller_region_contains_offset _ (stack_slot call 656 8 (by decide)).1 i width

structure FirstMaterial {base : Val} (call : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = wrapperPC base 0x11d
  sp : s.regs.get .rsp = wrapperStack call.cpu
  live : s.ms = none
  work : WorkRegisters call s
  h : blockAt s.mem (wrapperStack call.cpu + 704#64) = cipher 10 (aes128Expand call.key) (toBE 16 0)
  mask : blockAt s.mem (wrapperStack call.cpu + 720#64) = cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)
  accum : blockAt s.mem (wrapperStack call.cpu + 768#64) = toBE 16 0
  counter : blockAt s.mem (wrapperStack call.cpu + 800#64) = inc 32 (gcmJ0 call.iv)
  keys : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (encryptReadPlanes s (wrapperStack call.cpu + BitVec.ofNat 64 (64 * r.val))) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega)
  frame : ∀ p, ¬(workingRegion call.cpu).Contains p → s.mem.read p = (pushedMemory call.cpu 6).read p

def initialSetupEvents {base : Val} (call : Invocation base) : List Event :=
  initialEvents (wrapperPC base 0x5a) (wrapperStack call.cpu) (call.cpu.regs.get .rsi) ++
    [(wrapperPC base 0x118, CallSite.initial.instruction, [⟨true, wrapperStack call.cpu - 8#64, 8⟩])]

def setupBudget : Nat := 24 + expandBudget + encrypt4Budget

structure FirstMaterialTrace {base : Val} (call : Invocation base) (events : List Event) : Prop where
  phases : ∃ (entry first : Cpu) (beforeKey beforeCipher : List Event),
    LinkedReplay (family base) call.authority call.cpu beforeKey entry ∧ PlacedExpansion call entry ∧
    LinkedReplay (family base) call.authority call.cpu beforeCipher first ∧ FirstEncryptionReady call (executeExpand entry) first ∧
    events = ((expansionSetupEvents base (wrapperStack call.cpu) ++ expandEvents entry) ++ initialSetupEvents call) ++ encrypt4Events first

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4600000 in
theorem first_material {base : Val} (call : Invocation base) {guarded : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior guarded) (ready : OutputLengthChecked call guarded)
    (atBody : guarded.rip = wrapperPC base 0x4f) :
    ∃ events out, LinkedReplay (family base) call.authority guarded events out ∧ FirstMaterial call out ∧
      events.length ≤ setupBudget ∧ FirstMaterialTrace call events := by
  let keyEntry := step CallSite.expansion.instruction (execute expansionArgs guarded)
  let first := step CallSite.initial.instruction (initialPrepared (executeExpand keyEntry))
  let out := executeEncrypt4 first
  obtain ⟨_, setup, placed, placedMem, keyTrace⟩ := place_expansion call start ready atBody
  obtain ⟨expand, keyCost, expanded⟩ := expand_key call (start.append setup) placed
  have throughExpand := (start.append setup).append expand
  obtain ⟨_, init, layout, nonceTrace⟩ := initialize_blocks call throughExpand expanded
  have throughInit := throughExpand.append init
  obtain ⟨encrypted, cipherCost, done⟩ := initial_encrypt4 call throughInit layout (initialized_keys call expanded layout)
  have initialization := initialized_ctr_and_j0 call throughExpand expanded layout
  have zero := initialized_zero call expanded layout
  have y := initialized_hash_accum call expanded layout
  have h := done.blocks 0
  have mask := done.blocks 1
  rw [block_words, block_words] at h mask
  have convert : Vector.replicate 16 0 = toBE 16 0 := by decide +kernel
  obtain ⟨child, localBlocks⟩ := before_initial_cipher call layout
  refine ⟨_, out, ((setup.append expand).append init).append encrypted,
    ⟨done.returns, done.rsp, done.live, done.work, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [show Fin.val (0 : Fin 4) = 0 from rfl, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, zero, convert] using h
  · simpa only [show Fin.val (1 : Fin 4) = 1 from rfl, Nat.mul_one, BitVec.ofNat_eq_ofNat, BitVec.add_assoc,
      BitVec.reduceAdd, initialization.1] using mask
  · exact (first_cipher_keeps_block call layout done 768 (by decide) (by decide)).trans (y.trans convert)
  · exact (first_cipher_keeps_block call layout done 800 (by decide) (by decide)).trans initialization.2
  · intro round block
    have same : encryptReadPlanes out (wrapperStack call.cpu + BitVec.ofNat 64 (64 * round.val)) =
        encryptReadPlanes first (wrapperStack call.cpu + BitVec.ofNat 64 (64 * round.val)) := by
      funext lane
      unfold encryptReadPlanes
      apply Mem.readN_congr _ _ _ 8
      intro byte fits
      let p := laneAddress (wrapperStack call.cpu + BitVec.ofNat 64 (64 * round.val)) lane + BitVec.ofNat 64 byte
      have offset : 64 * round.val + 8 * lane.val + byte < 704 := by have := round.isLt; have := lane.isLt; omega
      have inside : (regionSlice (callStack call.cpu) 664 704).Contains p := by
        have bound := caller_region_contains_offset _ (workspace_region call 0 704 (by decide)).1 _ offset
        have here : (workSlot (wrapperStack call.cpu) 0 704).Contains p := by
          simpa only [p, workSlot, laneAddress, BitVec.ofNat_add, BitVec.add_zero, BitVec.add_assoc] using bound
        simpa only [workspace_slot_eq, Nat.add_zero] using here
      exact done.frame p
        (fun hit => regionSlices_disjoint _ 240 424 664 704 call.stackAccess.valid (by decide)
          (by change 664 + 704 ≤ 1536; decide) p ⟨child ▸ hit, inside⟩)
        (fun hit => regionSlices_disjoint _ 664 704 1368 64 call.stackAccess.valid (by decide)
          (by change 1368 + 64 ≤ 1536; decide) p ⟨inside, localBlocks ▸ hit⟩)
    rw [same]
    simpa only [encrypt4Keys, layout.schedule] using initialized_keys call expanded layout round block
  · intro p away
    have off (offset width : Nat) (fits : offset + width ≤ 1488) := outside_work call p away offset width fits
    have firstCipher := done.frame p (fun hit => off 240 424 (by decide) (child ▸ hit))
      (fun hit => off 1368 64 (by decide) (localBlocks ▸ hit))
    have initialMem : _ := layout.memory
    have initialized : _ := initial_local_frame call expanded.rsp p (by rw [workspace_slot_eq]; exact off 1368 112 (by decide))
    have beneath : expandStackRegion keyEntry = regionSlice (callStack call.cpu) 0 664 := by
      rw [expandStackRegion, expandStack, Crypto.Poly1305.X86_64.callerStack, placed.rsp, workspace_address]
      simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have keyspace : expandScheduleRegion keyEntry = regionSlice (callStack call.cpu) 664 704 := by
      rw [expandScheduleRegion, placed.schedule, workspace_address]
      rfl
    have expandMem := expanded.frame p (fun hit => off 0 664 (by decide) (beneath ▸ hit))
      (fun hit => off 664 704 (by decide) (keyspace ▸ hit))
    apply firstCipher.trans
    rw [initialMem]
    refine (link_frame call _ _ p (off 656 8 (by decide))).trans (initialized.trans (expandMem.trans ?_))
    rw [placedMem]
    exact link_frame call _ _ p (off 656 8 (by decide))
  · have beforeKey : (expansionSetupEvents base (wrapperStack call.cpu)).length = 3 := rfl
    have beforeEncrypt : (initialSetupEvents call).length = 21 := rfl
    rw [List.length_append, List.length_append, List.length_append, keyTrace, beforeKey, nonceTrace,
      show initialEvents (wrapperPC base 0x5a) (wrapperStack call.cpu) (call.cpu.regs.get .rsi) ++ _ =
        initialSetupEvents call from rfl, beforeEncrypt, setupBudget]
    omega
  · exact ⟨keyEntry, first, _, _, start.append setup, placed, throughInit, layout, by rw [keyTrace, nonceTrace]; rfl⟩

end Crypto.AES128GCMAD.X86_64
