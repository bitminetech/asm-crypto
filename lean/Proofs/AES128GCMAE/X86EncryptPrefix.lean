import Proofs.AES128GCMAE.X86InitialValues
import Proofs.AES128GCMAE.X86CipherRun
import Proofs.AES128GCMAE.X86HashPhase
import Proofs.AES128CTR.CounterEncoding

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR (readCounter readCounter_block blockInWords schedulePlanes_block)
open Crypto.AES128CTR.X86_64 (CtrXorSchedule ctrStackAllocation encryptStackRegion encryptBufferRegion encrypt4Buffer
  encrypt4WorkTop encrypt4Events executeEncrypt4 encryptReadPlanes laneAddress ctrXorEvents executeCtrXor encrypt4Budget)
open Crypto.Reference (aes128Expand gcmRequired gcmJ0)
open EthLib.Cryptography.Aes (cipher inc)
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

private theorem ctr_keys {base : Val} (call : Invocation base) {keyEntry expanded first encrypted target : Cpu}
    (expansion : ExpansionResult call keyEntry expanded) (entered : FirstEncryptionReady call expanded first)
    (done : InitialCipherResult call first encrypted) (args : PlacedCiphertext call target)
    (memory : target.mem = encrypted.mem.writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x133)) :
    CtrXorSchedule target (aes128Expand call.key) := by
  obtain ⟨stack, blocks⟩ := before_initial_cipher call entered
  intro r b
  have planes : encryptReadPlanes target (target.regs.get .rdi + BitVec.ofNat 64 (64 * r.val)) =
      encryptReadPlanes first (wrapperStack call.cpu + BitVec.ofNat 64 (64 * r.val)) := by
    rw [args.schedule]
    funext lane
    unfold encryptReadPlanes
    apply Mem.readN_congr _ _ _ 8
    intro i fits
    let p := laneAddress (wrapperStack call.cpu + BitVec.ofNat 64 (64 * r.val)) lane + BitVec.ofNat 64 i
    have offset : 64 * r.val + 8 * lane.val + i < 704 := by have := r.isLt; have := lane.isLt; omega
    have localSlot : (regionSlice (callStack call.cpu) 664 704).Contains p := by
      have located := caller_region_contains_offset _ (workspace_region call 0 704 (by decide)).1
        (64 * r.val + 8 * lane.val + i) offset
      have region : (workSlot (wrapperStack call.cpu) 0 704).Contains p := by
        simpa only [workSlot, p, laneAddress, BitVec.ofNat_add, BitVec.add_zero, BitVec.add_assoc] using located
      simpa only [workspace_slot_eq, Nat.add_zero] using region
    have outsideStack : ¬(encryptStackRegion first).Contains p := fun hit =>
      regionSlices_disjoint _ 240 424 664 704 call.stackAccess.valid (by decide)
        (by change 664 + 704 ≤ 1536; decide) p ⟨stack ▸ hit, localSlot⟩
    have outsideBlocks : ¬(encryptBufferRegion first).Contains p := fun hit =>
      regionSlices_disjoint _ 664 704 1368 64 call.stackAccess.valid (by decide)
        (by change 1368 + 64 ≤ 1536; decide) p ⟨localSlot, blocks ▸ hit⟩
    have link : ¬(Crypto.X86_64.MemoryEffect.write .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x133)).touches p := by
      rintro ⟨j, width, addr⟩
      have slot : wrapperStack call.cpu - 8#64 = (callStack call.cpu).base + 656#64 := by
        rw [workspace_address, show 664#64 = 656#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      have here : (regionSlice (callStack call.cpu) 656 8).Contains p := by
        rw [addr, slot]
        exact caller_region_contains_offset _ (stack_slot call 656 8 (by decide)).1 j width
      exact regionSlices_disjoint _ 656 8 664 704 call.stackAccess.valid (by decide)
        (by change 664 + 704 ≤ 1536; decide) p ⟨here, localSlot⟩
    change target.mem.read p = first.mem.read p
    rw [memory]
    exact (Crypto.X86_64.MemoryEffect.frame _ _ _ link).trans (done.frame p outsideStack outsideBlocks)
  rw [planes]
  simpa only [Crypto.AES128CTR.X86_64.encrypt4Keys, entered.schedule] using initialized_keys call expansion entered r b

structure InitialValues {base : Val} (call : Invocation base) (s : Cpu) : Prop where
  h : blockAt s.mem (wrapperStack call.cpu + 704#64) = cipher 10 (aes128Expand call.key) (toBE 16 0)
  mask : blockAt s.mem (wrapperStack call.cpu + 720#64) = cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)
  accum : blockAt s.mem (wrapperStack call.cpu + 768#64) = toBE 16 0

theorem ctr_stack_region {base : Val} (call : Invocation base) {s : Cpu} (placed : PlacedCiphertext call s) :
    ctrStackAllocation s = regionSlice (callStack call.cpu) 112 552 := by
  rw [ctrStackAllocation, Crypto.AES128CTR.X86_64.ctrXorStack, Crypto.Poly1305.X86_64.callerStack, placed.rsp, workspace_address]
  simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem ctr_keeps_block {base : Val} (call : Invocation base) {s out : Cpu}
    (placed : PlacedCiphertext call s) (correct : CiphertextResult call s out)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) (off : Nat) (fits : off + 16 ≤ 824) :
    blockAt out.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  apply block_at_congr
  intro i hi
  have inside := caller_region_contains_offset _ (workspace_region call off 16 fits).1 i hi
  change (workSlot (wrapperStack call.cpu) off 16).Contains _ at inside
  apply correct.frame
  · rw [workspace_slot_eq] at inside
    rw [ctr_stack_region call placed]
    exact fun hit => regionSlices_disjoint _ 112 552 _ 16 call.stackAccess.valid (by omega)
      (by change 664 + off + 16 ≤ 1536; omega) _ ⟨hit, inside⟩
  · intro hit
    exact call.stackOutput _ ⟨(workspace_region call off 16 fits).2 _ inside, (ciphertext_payload_geometry call room).2 _ hit⟩

def initialSetupEvents {base : Val} (call : Invocation base) : List Event :=
  initialEvents (wrapperPC base 0x4b) (wrapperStack call.cpu) (call.cpu.regs.get .rsi) ++
    [(wrapperPC base 0x109, CallSite.initial.instruction, [⟨true, wrapperStack call.cpu - 8#64, 8⟩])]

structure EncryptPrefixTrace {base : Val} (call : Invocation base) (events : List Event) : Prop where
  phases : ∃ (expanded first ctr : Cpu) (front prepared : List Event),
    LinkedReplay (family base) call.authority call.cpu front first ∧ FirstEncryptionReady call expanded first ∧
    LinkedReplay (family base) call.authority call.cpu prepared ctr ∧ PlacedCiphertext call ctr ∧
    CtrXorSchedule ctr (aes128Expand call.key) ∧
    events = ((initialSetupEvents call ++ encrypt4Events first) ++
      ciphertextSetupEvents base (wrapperStack call.cpu) (call.cpu.regs.get .rdx)) ++ ctrXorEvents ctr .low32

def workingRegion (s : Cpu) : Region := regionSlice (callStack s) 0 1488

theorem outside_work {base : Val} (call : Invocation base) (p : Val)
    (away : ¬(workingRegion call.cpu).Contains p) (off size : Nat) (fit : off + size ≤ 1488) :
    ¬(regionSlice (callStack call.cpu) off size).Contains p := by
  intro contained
  apply away
  exact Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ call.stackAccess.valid (by omega) fit
    (by change 0 + 1488 ≤ 1536; decide) _ contained

attribute [local irreducible] executeEncrypt4 executeCtrXor encrypt4Events ctrXorEvents initialPrepared

private theorem encrypt_prefix_frame {base : Val} (call : Invocation base) {entry expanded first after ctr out : Cpu}
    (expandedKeys : ExpansionResult call entry expanded) (ready : FirstEncryptionReady call expanded first)
    (result : InitialCipherResult call first after) (placed : PlacedCiphertext call ctr)
    (correct : CiphertextResult call ctr out)
    (memory : ctr.mem = after.mem.writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x133)) :
    ∀ p, ¬(workingRegion call.cpu).Contains p → ¬(ciphertextPayload call).Contains p → out.mem.read p = expanded.mem.read p := by
  intro p offWork offCipher
  have out (off bytes : Nat) (valid : off + bytes ≤ 1488) := outside_work call p offWork off bytes valid
  have ciphertext := correct.frame p (by rw [ctr_stack_region call placed]; exact out 112 552 (by decide)) offCipher
  have setup : ctr.mem.read p = after.mem.read p := by
    rw [memory]
    exact hash_link_frame call _ _ p (out 656 8 (by decide))
  obtain ⟨stack, blocks⟩ := before_initial_cipher call ready
  have firstCipher : after.mem.read p = first.mem.read p := result.frame p
    (fun hit => out 240 424 (by decide) (stack ▸ hit)) (fun hit => out 1368 64 (by decide) (blocks ▸ hit))
  have firstSetup : first.mem.read p = expanded.mem.read p := by
    have saved : first.mem = _ := ready.memory
    rw [saved]
    exact (hash_link_frame call _ _ p (out 656 8 (by decide))).trans (initial_local_frame call expandedKeys.rsp p
      (by rw [workspace_slot_eq]; exact out 1368 112 (by decide)))
  exact ciphertext.trans (setup.trans (firstCipher.trans firstSetup))

private theorem ciphertext_initial_values {base : Val} (call : Invocation base) {expanded first after ctr out : Cpu}
    (ready : FirstEncryptionReady call expanded first) (result : InitialCipherResult call first after)
    (placed : PlacedCiphertext call ctr) (correct : CiphertextResult call ctr out)
    (memory : ctr.mem = after.mem.writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x133))
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (data : blockAt first.mem (wrapperStack call.cpu + 720#64) = gcmJ0 call.iv)
    (blockZero : blockAt first.mem (wrapperStack call.cpu + 704#64) = Vector.replicate 16 (0 : UInt8))
    (accumZero : blockAt first.mem (wrapperStack call.cpu + 768#64) = Vector.replicate 16 (0 : UInt8)) :
    InitialValues call out := by
  have h0 := result.blocks 0
  have mask := result.blocks 1
  rw [block_words, block_words] at h0 mask
  have convert : Vector.replicate 16 0 = toBE 16 0 := by decide +kernel
  have hResult : blockAt after.mem (wrapperStack call.cpu + 704#64) =
      cipher 10 (aes128Expand call.key) (toBE 16 0) := by
    simpa only [show Fin.val (0 : Fin 4) = 0 from rfl, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
      blockZero, convert] using h0
  have maskResult : blockAt after.mem (wrapperStack call.cpu + 720#64) =
      cipher 10 (aes128Expand call.key) (gcmJ0 call.iv) := by
    simpa only [show Fin.val (1 : Fin 4) = 1 from rfl, Nat.mul_one, BitVec.ofNat_eq_ofNat, BitVec.add_assoc,
      BitVec.reduceAdd, data] using mask
  refine ⟨?_, ?_, ?_⟩
  · rw [ctr_keeps_block call placed correct room 704 (by decide), memory, block_link_keep call _ 704 (by decide)]
    exact hResult
  · rw [ctr_keeps_block call placed correct room 720 (by decide), memory, block_link_keep call _ 720 (by decide)]
    exact maskResult
  · rw [ctr_keeps_block call placed correct room 768 (by decide), memory, block_link_keep call _ 768 (by decide),
      first_cipher_keeps_block call ready result 768 (by decide) (by decide), accumZero]
    exact convert

set_option maxRecDepth 11000 in
private theorem complete_encrypt_prefix {base : Val} (call : Invocation base) {entry expanded first ctr : Cpu}
    {prior eInit eArgs : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior expanded) (expandedKeys : ExpansionResult call entry expanded)
    (init : LinkedReplay (family base) call.authority expanded eInit first) (ready : FirstEncryptionReady call expanded first)
    (trace : eInit = initialSetupEvents call)
    (encrypted : LinkedReplay (family base) call.authority first (encrypt4Events first) (executeEncrypt4 first))
    (cost : (encrypt4Events first).length ≤ encrypt4Budget) (result : InitialCipherResult call first (executeEncrypt4 first))
    (args : LinkedReplay (family base) call.authority (executeEncrypt4 first) eArgs ctr)
    (placed : PlacedCiphertext call ctr) (argsLength : eArgs.length = 8)
    (memory : ctr.mem = (executeEncrypt4 first).mem.writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x133))
    (argsTrace : eArgs = ciphertextSetupEvents base (wrapperStack call.cpu) (call.cpu.regs.get .rdx))
    (counter : (readCounter (byteView ctr.mem) (ctr.regs.get .rsi)).block = inc 32 (gcmJ0 call.iv))
    (keys : CtrXorSchedule ctr (aes128Expand call.key))
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ ctr out events, LinkedReplay (family base) call.authority expanded events out ∧
      CiphertextResult call ctr out ∧ InitialValues call out ∧ EncryptPrefixTrace call events ∧
      events.length ≤ 21 + encrypt4Budget + 8 + ctrBudget call.plaintext.bytes.size ∧
      (∀ p, ¬(workingRegion call.cpu).Contains p → ¬(ciphertextPayload call).Contains p → out.mem.read p = expanded.mem.read p) := by
  let after := executeEncrypt4 first
  have allData := initialized_ctr_and_j0 call start expandedKeys ready
  have blockZero := initialized_zero call expandedKeys ready
  have accumZero := initialized_hash_accum call expandedKeys ready
  have ciphertext := encrypt_ciphertext call (((start.append init).append encrypted).append args) placed room keys counter
  have cipherPath := ciphertext.1
  have cipherTime := ciphertext.2.1
  have correct := ciphertext.2.2
  have into := start.append init
  have values := ciphertext_initial_values call ready result placed correct memory room allData.1 blockZero accumZero
  refine ⟨ctr, executeCtrXor ctr .low32, _, ((init.append encrypted).append args).append cipherPath, correct,
    values, ?_, ?_, encrypt_prefix_frame call expandedKeys ready result placed correct memory⟩
  · exact ⟨expanded, first, ctr, _, _, into, ready, ((into.append encrypted).append args),
      placed, keys, by rw [trace, argsTrace]⟩
  · have initCount : eInit.length = 21 := by rw [trace]; rfl
    simp only [List.length_append, initCount, argsLength]
    omega

private theorem ciphertext_counter {base : Val} (call : Invocation base) {expanded first after ctr : Cpu}
    (ready : FirstEncryptionReady call expanded first) (result : InitialCipherResult call first after)
    (placed : PlacedCiphertext call ctr)
    (memory : ctr.mem = after.mem.writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x133))
    (expected : blockAt first.mem (wrapperStack call.cpu + 800#64) = inc 32 (gcmJ0 call.iv)) :
    (readCounter (byteView ctr.mem) (ctr.regs.get .rsi)).block = inc 32 (gcmJ0 call.iv) := by
  rw [placed.counter, readCounter_block]
  change blockAt ctr.mem (wrapperStack call.cpu + 800#64) = _
  rw [memory, block_link_keep call _ 800 (by decide), first_cipher_keeps_block call ready result 800 (by decide) (by decide)]
  exact expected

set_option maxRecDepth 11000 in
private theorem encrypt_prefix_from_first {base : Val} (call : Invocation base) {entry expanded : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior expanded) (expandedKeys : ExpansionResult call entry expanded)
    {first : Cpu} {eInit : List Event}
    (init : LinkedReplay (family base) call.authority expanded eInit first)
    (ready : FirstEncryptionReady call expanded first) (trace : eInit = initialSetupEvents call)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ ctr out events, LinkedReplay (family base) call.authority expanded events out ∧
      CiphertextResult call ctr out ∧ InitialValues call out ∧ EncryptPrefixTrace call events ∧
      events.length ≤ 21 + encrypt4Budget + 8 + ctrBudget call.plaintext.bytes.size ∧
      (∀ p, ¬(workingRegion call.cpu).Contains p → ¬(ciphertextPayload call).Contains p → out.mem.read p = expanded.mem.read p) := by
  have into := start.append init
  have encrypted := initial_encrypt4 call into ready (initialized_keys call expandedKeys ready)
  have result := encrypted.2.2
  have arguments := place_ciphertext call (into.append encrypted.1) result
  generalize step CallSite.ciphertext.instruction (execute ciphertextArgs (executeEncrypt4 first)) = ctr at arguments
  obtain ⟨eArgs, args, placed, argsLength, memory, argsTrace⟩ := arguments
  have counter := ciphertext_counter call ready result placed memory (initialized_ctr_and_j0 call start expandedKeys ready).2
  have keys := ctr_keys call expandedKeys ready result placed memory
  exact complete_encrypt_prefix call start expandedKeys init ready trace encrypted.1 encrypted.2.1 result args placed
    argsLength memory argsTrace counter keys room

set_option maxRecDepth 11000 in
theorem encrypt_prefix {base : Val} (call : Invocation base) {entry expanded : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior expanded) (expandedKeys : ExpansionResult call entry expanded)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ ctr out events, LinkedReplay (family base) call.authority expanded events out ∧
      CiphertextResult call ctr out ∧ InitialValues call out ∧ EncryptPrefixTrace call events ∧
      events.length ≤ 21 + encrypt4Budget + 8 + ctrBudget call.plaintext.bytes.size ∧
      (∀ p, ¬(workingRegion call.cpu).Contains p → ¬(ciphertextPayload call).Contains p → out.mem.read p = expanded.mem.read p) := by
  have setup := initialize_blocks call start expandedKeys
  obtain ⟨events, run, placed, trace⟩ := setup
  exact encrypt_prefix_from_first call start expandedKeys run placed trace room

end Crypto.AES128GCMAE.X86_64
