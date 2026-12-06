import Proofs.AES128GCMAE.ARMEncryptPrefix
import Proofs.AES128GCMAE.ARMHashLengths


namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation read8_of_cell caller_region_contains_offset runDecoded)
open Crypto.AES128CTR.ARM64 (decoded_register_frame expandBudget encrypt4Budget ctrXorBudget)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Reference (gcmJ0 gcmBlockValue gcmRequired aes128Expand)
open EthLib.Base.ByteOrder (toBE)
open EthLib.Cryptography.Aes (cipher)
open AES128GHASH (ethUpdate)
open AES128GHASH.ARM64 (limbsAt limbsAt_bytes)

def hashKeyValue {base : Addr} (call : Invocation base) : AES128GHASH.Block :=
  gcmBlockValue (cipher 10 (aes128Expand call.key) (toBE 16 0))

theorem limbs_block_value (m : Arm64.Memory) (p : Addr) : (limbsAt m p).pack = gcmBlockValue (blockAt m p) := by
  rw [limbsAt_bytes]
  simp only [gcmBlockValue, blockAt, Vector.toList_ofFn, AES128GHASH.ARM64.blockOfBytes, AES128GHASH.ARM64.bytesAt]

private theorem zero_value : gcmBlockValue (toBE 16 0) = 0#128 := by
  simp only [gcmBlockValue, EthLib.Base.ByteOrder.ofBE_toBE, Nat.zero_mod]

theorem WorkRegisters.hash_return {base : Addr} (call : Invocation base) {s out : State} {message : ByteArray}
    (args : WorkRegisters call.cpu s) (returned : HashReturned call s out message) : WorkRegisters call.cpu out :=
  ⟨(returned.registers 19 (by decide) (by decide)).trans args.key,
    (returned.registers 20 (by decide) (by decide)).trans args.iv,
    (returned.registers 21 (by decide) (by decide)).trans args.plaintext,
    (returned.registers 22 (by decide) (by decide)).trans args.associated,
    (returned.registers 23 (by decide) (by decide)).trans args.output,
    (returned.registers 24 (by decide) (by decide)).trans args.count⟩

theorem hash_keeps_block {base : Addr} (call : Invocation base) {s out : State} {message : ByteArray}
    (returned : HashReturned call s out message) (offset : Nat) (ordered : offset + 16 ≤ 768) :
    blockAt out.mem (workspaceBase call.cpu + BitVec.ofNat 64 offset) = blockAt s.mem (workspaceBase call.cpu + BitVec.ofNat 64 offset) := by
  apply Vector.ext
  intro i bound
  simp only [blockAt, Vector.getElem_ofFn]
  congr 1
  let p := workspaceBase call.cpu + BitVec.ofNat 64 offset + BitVec.ofNat 64 i
  have inSlot : (⟨workspaceBase call.cpu + BitVec.ofNat 64 offset, 16⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call offset 16 (by omega)) _ bound
  have noStack : ¬(stackRegion (workspaceBase call.cpu) 16).Contains p :=
    fun hit => child_slot_disjoint call 16 offset 16 (by decide) (by omega) p ⟨hit, inSlot⟩
  have noHash : ¬(⟨workspaceBase call.cpu + 768#64, 16⟩ : Region).Contains p :=
    fun hit => slot_disjoint call offset 16 768 16 ordered (by decide) p ⟨inSlot, hit⟩
  exact read8_of_cell p (returned.frame p noHash noStack)

theorem hash_keeps_ciphertext {base : Addr} (call : Invocation base) {s out : State} {message : ByteArray}
    (returned : HashReturned call s out message) (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat)
    (p : Addr) (inside : (ciphertextPayload call).Contains p) : out.mem.cells p = s.mem.cells p := by
  have target := ciphertext_payload_inside call room p inside
  exact returned.frame p
    (fun hit => call.stackOutput p ⟨slot_inside call 768 16 (by decide) p hit, target⟩)
    (fun hit => call.stackOutput p ⟨child_inside call 16 (by decide) p hit, target⟩)

def hashSetup {base : Addr} (call : Invocation base) : HashSite → List InstructionObservation
  | .associated => aadSetupEvents (base + 0xd0#64) (workspaceBase call.cpu) (call.cpu.readReg64 .x3)
  | .ciphertext => hashCiphertextEvents (base + 0xf0#64) (workspaceBase call.cpu)
  | .lengths => hashLengthEvents (base + 0x104#64) (workspaceBase call.cpu) (call.cpu.readReg64 .x3)

def HashSite.pointer {base : Addr} (call : Invocation base) : HashSite → Addr
  | .associated => (aadPayload call).base
  | .ciphertext => (ciphertextPayload call).base
  | .lengths => workspaceBase call.cpu + 784#64

def HashSite.length {base : Addr} (call : Invocation base) : HashSite → Nat
  | .associated => call.associated.bytes.size
  | .ciphertext => call.plaintext.bytes.size
  | .lengths => 16

structure HashPhaseTrace {base : Addr} (call : Invocation base) (site : HashSite) (obs : List InstructionObservation) (out : State) : Prop where
  phase : ∃ s childEvents, HashWindow call s ∧ s.readReg64 .x2 = site.pointer call ∧
    (AES128GHASH.ARM64.count s).toNat = site.length call ∧ HashTrace base site s childEvents out ∧ obs = hashSetup call site ++ childEvents

theorem HashPhaseTrace.same_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {site : HashSite} {out result : State} {xs ys : List InstructionObservation}
    (first : HashPhaseTrace a site xs out) (second : HashPhaseTrace b site ys result) : xs = ys := by
  obtain ⟨s, _, windowA, sourceA, lengthA, traceA, actualA⟩ := first.phase
  obtain ⟨t, _, windowB, sourceB, lengthB, traceB, actualB⟩ := second.phase
  have stack := workspace_public same
  have aadArg := same.registers .x3 (by simp)
  have pointer : site.pointer a = site.pointer b := by
    cases site
    · simp only [HashSite.pointer, aadPayload, Crypto.HMACSHA256.regionSlice, aadBuffer]
      rw [aadArg, same.aadOffset]
    · exact (payload_public same).2
    · exact congrArg (· + 784#64) stack
  have size : site.length a = site.length b := by cases site <;> simp [HashSite.length, same.aadCount, same.inputCount]
  have args : HashCallPublic s t := ⟨windowA.stack.trans (stack.trans windowB.stack.symm),
    windowA.state.trans ((congrArg (· + 768#64) stack).trans windowB.state.symm),
    windowA.key.trans ((congrArg (· + 704#64) stack).trans windowB.key.symm),
    sourceA.trans (pointer.trans sourceB.symm), BitVec.eq_of_toNat_eq (lengthA.trans (size.trans lengthB.symm))⟩
  rw [actualA, actualB, traceA.same_observations traceB args]
  cases site <;> simp only [hashSetup, stack, aadArg]

structure HashPrefix {base : Addr} (call : Invocation base) (s : State) (value : AES128GHASH.Block) : Prop where
  live : s.status = .Running
  stack : s.sp = workspaceBase call.cpu
  work : WorkRegisters call.cpu s
  cursor : s.readReg64 .x25 = (ciphertextPayload call).base
  accumulator : (limbsAt s.mem (workspaceBase call.cpu + 768#64)).pack = value
  key : (limbsAt s.mem (workspaceBase call.cpu + 704#64)).pack = hashKeyValue call
  frame : ∀ p, ¬(workingStack call.cpu).Contains p → ¬(ciphertextPayload call).Contains p →
    s.mem.cells p = (frameMem call.cpu 96#64).cells p
  mask : blockAt s.mem (workspaceBase call.cpu + 720#64) = cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)
  ciphertext : ∀ i (inside : i < (referenceCiphertext call).size),
    s.mem.read8 ((ciphertextPayload call).base + BitVec.ofNat 64 i) = (referenceCiphertext call)[i].toBitVec

private theorem initial_hash_prefix {base : Addr} (call : Invocation base) {entry s : State} (prefixRun : CipherPrefix call entry s) :
    HashPrefix call s 0#128 := by
  refine ⟨prefixRun.ciphertext.running, prefixRun.ciphertext.stack, prefixRun.ciphertext.work, prefixRun.ciphertext.cursor,
    ?_, ?_, prefixRun.frame, prefixRun.tagMask, ?_⟩
  · rw [limbs_block_value, prefixRun.accumulator, zero_value]
  · rw [limbs_block_value, prefixRun.hashKey]
    rfl
  · intro i hi
    exact prefixRun.ciphertext.bytes i (by simpa only [ciphertext_reference_size] using hi)

private theorem preserve_hash_prefix {base : Addr} {call : Invocation base} {s out : State} {value : AES128GHASH.Block}
    (old : HashPrefix call s value) (alive : out.status = .Running) (stack : out.sp = workspaceBase call.cpu)
    (args : WorkRegisters call.cpu out) (cursor : out.readReg64 .x25 = s.readReg64 .x25) (mem : out.mem = s.mem) :
    HashPrefix call out value :=
  ⟨alive, stack, args, cursor.trans old.cursor,
    by rw [mem]; exact old.accumulator,
    by rw [mem]; exact old.key,
    by rw [mem]; exact old.frame,
    by rw [mem]; exact old.mask,
    by intro i hi; rw [mem]; exact old.ciphertext i hi⟩

private theorem prefix_after_hash {base : Addr} (call : Invocation base) {s out : State}
    {value : AES128GHASH.Block} {message : ByteArray} (old : HashPrefix call s value)
    (returned : HashReturned call s out message) (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    HashPrefix call out (ethUpdate value (hashKeyValue call) message) := by
  refine ⟨returned.running, returned.stack, old.work.hash_return call returned,
    (returned.registers 25 (by decide) (by decide)).trans old.cursor, ?_, ?_, ?_, ?_, ?_⟩
  · rw [returned.value, old.accumulator, old.key]
  · rw [limbs_block_value, hash_keeps_block call returned 704 (by decide), ← limbs_block_value]
    exact old.key
  · intro p outside offCiphertext
    exact (returned.frame p (fun hit => outside (working_slot_inside call 768 16 (by decide) p hit))
      (fun hit => outside (working_child_inside call 16 (by decide) p hit))).trans (old.frame p outside offCiphertext)
  · exact (hash_keeps_block call returned 720 (by decide)).trans old.mask
  · intro i bound
    let p := (ciphertextPayload call).base + BitVec.ofNat 64 i
    have fit : i < (ciphertextPayload call).bytes := by
      simpa only [ciphertextPayload, Crypto.HMACSHA256.regionSlice, ciphertext_reference_size] using bound
    have inside : (ciphertextPayload call).Contains p :=
      caller_region_contains_offset _ (ciphertext_payload_valid call room) _ fit
    exact (read8_of_cell p (hash_keeps_ciphertext call returned room p inside)).trans (old.ciphertext i bound)

set_option maxRecDepth 11500 in
set_option maxHeartbeats 3500000 in
theorem authenticate_associated {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu prior s) (atSetup : s.pc = base + 0xd0#64)
    (initial : HashPrefix call s 0#128) (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    ∃ obs out, LinkedExecution (imageAt base) s obs out ∧ out.pc = base + 0xf0#64 ∧
      HashPrefix call out (ethUpdate 0 (hashKeyValue call) call.associated.bytes) ∧
      obs.length ≤ 8 + AES128GHASH.ARM64.budget call.associated.bytes.size ∧
      HashPhaseTrace call .associated obs out := by
  let t := runDecoded setAssociated s
  obtain ⟨setupEvents, setup, ready, setupBound, setupTrace⟩ := place_associated call start atSetup initial.live initial.stack initial.work
  have data : HashData t call.associated.bytes := by
    refine ⟨ready.length.symm, ?_⟩
    intro i hi
    rw [ready.pointer]
    exact ready.bytes i hi
  have cursor : t.readReg64 .x25 = s.readReg64 .x25 :=
    (decoded_register_frame (fun i => i == 25) setAssociated s (by decide +kernel)).regs 25#5 (by decide)
  have before := preserve_hash_prefix initial ready.window.current ready.window.stack ready.work cursor ready.memory
  obtain ⟨events, out, encoded, childBound, finished, site, trace⟩ := update_hash call (start.append setup) ready.window call.associated.bytes data
  have siteEq := trace.site_at (expected := .associated) ready.pc
  subst site
  have pc : out.pc = base + 0xf0#64 := by rw [finished.returns, ready.pc, BitVec.add_assoc]; rfl
  refine ⟨_, out, setup.append encoded, pc, prefix_after_hash call before finished room, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · exact ⟨t, events, ready.window, ready.pointer, ready.length, trace, congrArg (· ++ events) setupTrace⟩

set_option maxRecDepth 11500 in
set_option maxHeartbeats 3300000 in
theorem authenticate_ciphertext {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    {value : AES128GHASH.Block} (start : LinkedExecution (imageAt base) call.cpu prior s) (atSetup : s.pc = base + 0xf0#64)
    (initial : HashPrefix call s value) (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    ∃ obs out, LinkedExecution (imageAt base) s obs out ∧ out.pc = base + 0x104#64 ∧
      HashPrefix call out (ethUpdate value (hashKeyValue call) (referenceCiphertext call)) ∧
      obs.length ≤ 5 + AES128GHASH.ARM64.budget call.plaintext.bytes.size ∧
      HashPhaseTrace call .ciphertext obs out := by
  let t := runDecoded hashCiphertext s
  obtain ⟨setupEvents, setup, window, data, work, atHash, memory, setupBound, source, count, setupTrace⟩ := place_hash_ciphertext call start atSetup
    initial.stack initial.live initial.work initial.cursor room initial.ciphertext
  have cursor : t.readReg64 .x25 = s.readReg64 .x25 :=
    (decoded_register_frame (fun i => i == 25) hashCiphertext s (by decide +kernel)).regs 25#5 (by decide)
  have before := preserve_hash_prefix initial window.current window.stack work cursor memory
  obtain ⟨events, out, encoded, childBound, finished, site, trace⟩ := update_hash call (start.append setup) window (referenceCiphertext call) data
  have siteEq := trace.site_at (expected := .ciphertext) atHash
  subst site
  have pc : out.pc = base + 0x104#64 := by rw [finished.returns, atHash, BitVec.add_assoc]; rfl
  refine ⟨_, out, setup.append encoded, pc, prefix_after_hash call before finished room, ?_, ?_⟩
  · simp only [List.length_append]
    rw [ciphertext_reference_size call] at childBound
    omega
  · exact ⟨t, events, window, source, count, trace, congrArg (· ++ events) setupTrace⟩

private theorem lengths_keep_block {base : Addr} (call : Invocation base) {s out : State}
    (placed : LengthsReady call s out) (offset : Nat) (ordered : offset + 16 ≤ 784) :
    blockAt out.mem (workspaceBase call.cpu + BitVec.ofNat 64 offset) = blockAt s.mem (workspaceBase call.cpu + BitVec.ofNat 64 offset) := by
  apply Vector.ext
  intro i bound
  simp only [blockAt, Vector.getElem_ofFn]
  congr 1
  let p := workspaceBase call.cpu + BitVec.ofNat 64 offset + BitVec.ofNat 64 i
  have inSlot : (⟨workspaceBase call.cpu + BitVec.ofNat 64 offset, 16⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call offset 16 (by omega)) _ bound
  have apart : ¬(⟨workspaceBase call.cpu + 784#64, 16⟩ : Region).Contains p :=
    fun hit => slot_disjoint call offset 16 784 16 ordered (by decide) p ⟨inSlot, hit⟩
  exact read8_of_cell p (placed.frame p apart)

set_option maxRecDepth 11500 in
set_option maxHeartbeats 3300000 in
theorem authenticate_lengths {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    {value : AES128GHASH.Block} (start : LinkedExecution (imageAt base) call.cpu prior s)
    (atSetup : s.pc = base + 0x104#64) (initial : HashPrefix call s value)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    ∃ obs out, LinkedExecution (imageAt base) s obs out ∧ out.pc = base + 0x138#64 ∧
      HashPrefix call out (ethUpdate value (hashKeyValue call) (lengthPayload call)) ∧
      obs.length ≤ 13 + AES128GHASH.ARM64.budget 16 ∧ HashPhaseTrace call .lengths obs out := by
  let t := runDecoded hashLengths s
  obtain ⟨setupEvents, setup, placed, setupBound, setupTrace⟩ := place_hash_lengths call start atSetup initial.stack initial.live initial.work
  have cursor : t.readReg64 .x25 = s.readReg64 .x25 :=
    (decoded_register_frame (fun i => i == 25) hashLengths s (by decide +kernel)).regs 25#5 (by decide)
  have before : HashPrefix call t value := by
    refine ⟨placed.window.current, placed.window.stack, placed.work, cursor.trans initial.cursor,
      ?_, ?_, ?_, (lengths_keep_block call placed 720 (by decide)).trans initial.mask, ?_⟩
    · rw [limbs_block_value, lengths_keep_block call placed 768 (by decide), ← limbs_block_value]
      exact initial.accumulator
    · rw [limbs_block_value, lengths_keep_block call placed 704 (by decide), ← limbs_block_value]
      exact initial.key
    · intro p outside offCiphertext
      exact (placed.frame p (fun hit => outside (working_slot_inside call 784 16 (by decide) p hit))).trans
        (initial.frame p outside offCiphertext)
    · intro i bound
      let p := (ciphertextPayload call).base + BitVec.ofNat 64 i
      have fit : i < (ciphertextPayload call).bytes := by
        simpa only [ciphertextPayload, Crypto.HMACSHA256.regionSlice, ciphertext_reference_size] using bound
      have inside : (ciphertextPayload call).Contains p :=
        caller_region_contains_offset _ (ciphertext_payload_valid call room) _ fit
      have outside : ¬(⟨workspaceBase call.cpu + 784#64, 16⟩ : Region).Contains p :=
        fun hit => call.stackOutput p ⟨slot_inside call 784 16 (by decide) p hit, ciphertext_payload_inside call room p inside⟩
      exact (read8_of_cell p (placed.frame p outside)).trans (initial.ciphertext i bound)
  obtain ⟨events, out, encoded, childBound, finished, site, trace⟩ := update_hash call (start.append setup) placed.window (lengthPayload call) placed.data
  have siteEq := trace.site_at (expected := .lengths) placed.pc
  subst site
  have pc : out.pc = base + 0x138#64 := by rw [finished.returns, placed.pc, BitVec.add_assoc]; rfl
  refine ⟨_, out, setup.append encoded, pc, prefix_after_hash call before finished room, ?_, ?_⟩
  · simp only [List.length_append]
    rw [length_payload_size call] at childBound
    omega
  · exact ⟨t, events, placed.window, placed.source, placed.count, trace, congrArg (· ++ events) setupTrace⟩

def authenticationValue {base : Addr} (call : Invocation base) : AES128GHASH.Block :=
  let h := hashKeyValue call
  let a := ethUpdate 0 h call.associated.bytes
  let c := ethUpdate a h (referenceCiphertext call)
  AES128GHASH.mul (c ^^^ gcmBlockValue (Crypto.Reference.gcmLengths call.associated.bytes.size call.plaintext.bytes.size)) h

private theorem length_payload_block {base : Addr} (call : Invocation base) :
    AES128GHASH.ethPaddedBlock (lengthPayload call) 0 =
      gcmBlockValue (Crypto.Reference.gcmLengths call.associated.bytes.size call.plaintext.bytes.size) := by
  unfold AES128GHASH.ethPaddedBlock gcmBlockValue
  congr 2

private theorem length_update {base : Addr} (call : Invocation base) (y h : AES128GHASH.Block) :
    ethUpdate y h (lengthPayload call) = AES128GHASH.mul
      (y ^^^ gcmBlockValue (Crypto.Reference.gcmLengths call.associated.bytes.size call.plaintext.bytes.size)) h := by
  unfold ethUpdate
  rw [length_payload_size]
  change AES128GHASH.mul (y ^^^ AES128GHASH.ethPaddedBlock (lengthPayload call) 0) h = _
  rw [length_payload_block]

structure AcceptedBodyTrace {base : Addr} (call : Invocation base) (obs : List InstructionObservation) (out : State) : Prop where
  segments : ∃ ctrEntry aadOut ciphertextOut cipher aad ciphertext lengths,
    CipherPrefixTrace call ctrEntry cipher ∧ HashPhaseTrace call .associated aad aadOut ∧
    HashPhaseTrace call .ciphertext ciphertext ciphertextOut ∧ HashPhaseTrace call .lengths lengths out ∧
    obs = ((cipher ++ aad) ++ ciphertext) ++ lengths

theorem AcceptedBodyTrace.same_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {xs ys : List InstructionObservation} {out result : State} (left : AcceptedBodyTrace a xs out)
    (right : AcceptedBodyTrace b ys result) : xs = ys := by
  obtain ⟨_, _, _, _, _, _, _, cA, aA, dA, lA, obsA⟩ := left.segments
  obtain ⟨_, _, _, _, _, _, _, cB, aB, dB, lB, obsB⟩ := right.segments
  rw [obsA, obsB, cA.same_observations same cB, aA.same_observations same aB,
    dA.same_observations same dB, lA.same_observations same lB]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem authenticated_encryption_body {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    ∃ obs out, LinkedExecution (imageAt base) call.cpu obs out ∧ out.pc = base + 0x138#64 ∧
      HashPrefix call out (authenticationValue call) ∧
      obs.length ≤ 78 + expandBudget + encrypt4Budget + ctrXorBudget call.plaintext.bytes.size +
        AES128GHASH.ARM64.budget call.associated.bytes.size +
        AES128GHASH.ARM64.budget call.plaintext.bytes.size + AES128GHASH.ARM64.budget 16 ∧ AcceptedBodyTrace call obs out := by
  obtain ⟨cipherObs, entry, cipherOut, cipherRun, encrypted, cipherBound, cipherTrace⟩ := encrypt_prefix call room
  obtain ⟨associatedObs, associatedOut, associatedRun, associatedPC, associated, associatedBound, associatedTrace⟩ :=
    authenticate_associated call cipherRun encrypted.ciphertext.pc (initial_hash_prefix call encrypted) room
  have afterAssoc := cipherRun.append associatedRun
  obtain ⟨ciphertextObs, hashedOut, ciphertextRun, hashPC, hashed, hashBound, hashTrace⟩ :=
    authenticate_ciphertext call afterAssoc associatedPC associated room
  have afterCipher := afterAssoc.append ciphertextRun
  obtain ⟨lengthObs, out, lengthRun, donePC, done, lengthBound, lengthTrace⟩ := authenticate_lengths call afterCipher hashPC hashed room
  rw [length_update] at done
  refine ⟨_, out, afterCipher.append lengthRun, donePC, done, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · exact ⟨entry, associatedOut, hashedOut, cipherObs, associatedObs, ciphertextObs, lengthObs,
      cipherTrace, associatedTrace, hashTrace, lengthTrace, rfl⟩

end Crypto.AES128GCMAE.ARM64
