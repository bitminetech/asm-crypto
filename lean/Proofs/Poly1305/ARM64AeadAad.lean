import Proofs.Poly1305.ARM64AeadData

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256.ARM64 (destinations)

def cipherLength {base mode} (call : AeadInvocation base mode) : Nat :=
  mode.ciphertextSize call.text.bytes

def authenticatedSource {base mode} (call : AeadInvocation base mode) : Region :=
  regionSlice (aeadOutputRegion call.cpu call.capacity) 24 (cipherLength call)

theorem AeadInvocation.cipher_output_valid {base mode} (call : AeadInvocation base mode)
    (accepts : gatesRead mode call.text.bytes.size call.capacity = none) :
    (authenticatedSource call).Valid ∧ ∀ p, (authenticatedSource call).Contains p → (aeadOutputRegion call.cpu call.capacity).Contains p := by
  have capacity := (aead_accepted accepts).2
  have fit : 24 + cipherLength call ≤ call.capacity := by
    unfold cipherLength
    cases mode <;> simp [AeadMode.required, AeadMode.minimumCapacity, AeadMode.ciphertextSize] at capacity ⊢ <;> omega
  exact ⟨regionSlice_valid _ _ _ call.outputExtent fit, regionSlice_inside _ _ _ call.outputExtent fit⟩

theorem CiphertextReady.inputs_kept {base mode call block ciphertext out}
    (ready : CiphertextReady base mode call block ciphertext out)
    (accepts : gatesRead mode call.text.bytes.size call.capacity = none)
    (r : Region) (member : r ∈ aeadInputRegions call.cpu call.text call.aad) :
    ∀ p, r.Contains p → out.mem.cells p = call.cpu.mem.cells p := by
  intro p hp
  apply ready.frame p
  · exact caller_outside_delta _ call.stackExtent p (fun hs => call.stackInputs r member p ⟨hs, hp⟩)
  · intro h
    cases h
    have out := call.cipher_output_valid accepts
    exact caller_outside_delta _ out.1 p (fun hc => call.outputInputs r member p ⟨out.2 _ hc, hp⟩)

theorem checked_helper_reg {base id s out events} (run : ReturnedCall base id s out events) (i : Fin 7) :
    out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
    s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
  have h := i.isLt
  have index : 18 + (i.val + 1) = 19 + i.val := by omega
  have distinct : BitVec.ofNat 5 (18 + (i.val + 1)) ≠ 30#5 := by
    intro x
    have same := congrArg BitVec.toNat x
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 18 + (i.val + 1) < 2 ^ 5)] at same
    omega
  simpa only [index] using run.keeps_gpr ⟨i.val + 1, by omega⟩ distinct

def dataCall : AeadMode → CallId
  | .seal => .sealData
  | .openPacket => .openData

def dataOffset : AeadMode → Nat
  | .seal => 0xc8
  | .openPacket => 0xac

theorem aead_aad_checked (mode : AeadMode) :
    checkStraightLine (routineImage (aeadRoutine mode).bytes) (aadOffset mode) aeadAadArgs = true := by
  cases mode
  · exact aead_fragments_checked.2.2.2.2.2.2.1
  · exact aead_fragments_checked.2.2.2.2.2.2.2.1

theorem aad_site (mode : AeadMode) :
    (aadCall mode).site.caller = aeadRoutine mode ∧ (aadCall mode).site.callee = .absorb ∧
    BitVec.ofNat 64 (aadOffset mode) + 32#64 = BitVec.ofNat 64 (aadCall mode).site.offset := by
  cases mode <;> exact ⟨rfl, rfl, rfl⟩

theorem aad_resume (mode : AeadMode) (base : Word) :
    (aadCall mode).resume base = (aeadRoutine mode).address base + BitVec.ofNat 64 (dataOffset mode) := by
  cases mode <;> rfl

theorem mac_args_keeps (ops : List Arm64.Instr) (s : Arm64.State) (i : Fin 7)
    (which : ops = aeadAadArgs ∨ ops = aeadDataArgs ∨ ops = aeadLengthsArgs ∨ ops = aeadEmitArgs) :
    (runDecoded ops s).readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
    s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
  have check : ∀ j : Fin 7, (aeadAadArgs ++ aeadDataArgs ++ aeadLengthsArgs ++ aeadEmitArgs).all
    (fun ins => (destinations ins).all fun r => decide (r ≠ .gpr (BitVec.ofNat 5 (19 + j.val)))) = true := by decide +kernel
  rcases which with rfl | rfl | rfl | rfl
  all_goals
    apply preserves_arguments
    · decide +kernel
    · intro op hit
      have seen : op ∈ aeadAadArgs ++ aeadDataArgs ++ aeadLengthsArgs ++ aeadEmitArgs := by simp [hit]
      intro wrote
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (check i) op seen) _ wrote) rfl

def aadPart {base mode} (call : AeadInvocation base mode) (block : Arm64.Memory) : Nat :=
  let key := aeadKeyWords call.cpu block
  nativeAbsorb (initWord key 3).toNat (initWord key 4).toNat 0 (messageChunks call.aad.bytes) true

structure AeadAuthenticated (base : Word) (mode : AeadMode) (call : AeadInvocation base mode)
    (block : Arm64.Memory) (ciphertext : ByteArray) (acc : Nat) (out : Arm64.State) : Prop where
  stack : out.sp = aeadWorkspace call.cpu
  live : out.status = .Running
  regs : ∀ i : Fin 5, out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
    call.cpu.readReg64 (.gpr (BitVec.ofNat 5 i.val))
  count : (out.readReg64 .x24).toNat = cipherLength call
  pointer : out.readReg64 .x25 = ciphertextAddr call.cpu call.text mode
  key : Crypto.ChaCha20.readBytes block (aeadWorkspace call.cpu) 32 =
    EthLib.Cryptography.ChaCha20Poly1305.poly1305Key call.key call.nonce
  accumulator : AeadAccumulator call.cpu (aeadKeyWords call.cpu block) acc out
  size : ciphertext.size = cipherLength call
  bytes : ciphertext = messageAt out.mem (ciphertextAddr call.cpu call.text mode) ciphertext.size
  sealReference : mode = .seal → Crypto.Reference.chacha20Xor call.key 1 call.nonce call.text.bytes = .ok ciphertext
  openReference : mode = .openPacket → ciphertext = call.text.bytes.extract 0 (cipherLength call)
  saved : AeadSavedFrame call.cpu out.mem
  frame : ∀ p, 464 ≤ (p - (aeadStack call.cpu).base).toNat →
    (mode = .seal → cipherLength call ≤ (p - ciphertextAddr call.cpu call.text mode).toNat) →
    out.mem.cells p = call.cpu.mem.cells p

theorem absorb_outside {base mode} (call : AeadInvocation base mode) (p : Word)
    (outside : 368 ≤ (p - (aeadStack call.cpu).base).toNat) :
    16 ≤ (p - aeadAbsorbFloor call.cpu).toNat ∧ 24 ≤ (p - aeadStatePtr call.cpu).toNat := by
  rw [aead_absorb_floor, aead_state_address, copy_offset_distance _ _ 192 (by omega),
    copy_offset_distance _ _ 272 (by omega)]
  omega

theorem cipher_off_stack {base mode} (call : AeadInvocation base mode)
    (accepts : gatesRead mode call.text.bytes.size call.capacity = none) (i : Nat) (hi : i < cipherLength call) :
    464 ≤ (ciphertextAddr call.cpu call.text mode + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat := by
  apply caller_outside_delta _ call.stackExtent
  intro hs
  cases mode
  · have placed := call.cipher_output_valid accepts
    exact call.stackOutput _ ⟨hs, placed.2 _ (caller_region_contains_offset _ placed.1 i hi)⟩
  · have nk : cipherLength call ≤ call.text.bytes.size := Nat.sub_le _ _
    have bound : call.text.offset + cipherLength call ≤ call.text.size := by
      obtain ⟨_, _, _, _⟩ := call.textLayout
      omega
    let slice := aeadInputPayload call.cpu call.text (cipherLength call)
    have extent : slice.Valid := regionSlice_valid _ _ _ call.text_extent bound
    have within := regionSlice_inside _ _ _ call.text_extent bound _
      (caller_region_contains_offset slice extent i hi)
    exact call.stackInputs _ (by simp [aeadInputRegions, aeadTextRegion]) _ ⟨hs, within⟩

theorem aead_encoded_message {m : Arm64.Memory} {p : Word} {value : Crypto.Reference.ByteList}
    (encoding : EncodedByteList m p value) :
    messageAt m (p + BitVec.ofNat 64 value.offset) value.bytes.size = value.bytes := by
  apply ByteArray.ext
  apply Array.ext
  · exact messageAt_size _ _ _
  · intro i hi hj
    change (messageAt m (p + BitVec.ofNat 64 value.offset) value.bytes.size)[i]'hi = value.bytes[i]'hj
    rw [messageAt_get, BitVec.add_assoc, ← BitVec.ofNat_add, encoding.bytes ⟨i, hj⟩, getElem!_pos value.bytes i hj]

structure AeadAadTrace {base mode} (call : AeadInvocation base mode) (events : List InstructionObservation) : Prop where
  trace : ∃ tail,
    events = stepEvents ((aeadRoutine mode).address base + BitVec.ofNat 64 (aadOffset mode)) (aeadWorkspace call.cpu)
      [[], traceReads (call.cpu.readReg64 .x3) [8#64], [], traceReads (call.cpu.readReg64 .x3) [16#64], [],
        [], traceWrites (aeadWorkspace call.cpu) [0#64, 8#64], []] ++ tail ∧
    HelperTrace base (aadCall mode) ⟨aeadWorkspace call.cpu, aeadStatePtr call.cpu,
      call.cpu.readReg64 .x3 + BitVec.ofNat 64 call.aad.offset, call.aad.bytes.size, aeadWorkspace call.cpu⟩ tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9200000 in
theorem aead_absorb_aad {base mode block ciphertext s first} (call : AeadInvocation base mode)
    (prior : AeadReplay base call.cpu first s) (ready : CiphertextReady base mode call block ciphertext s)
    (accepts : gatesRead mode call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay base call.cpu (first ++ events) out ∧
      events.length ≤ 90 * call.aad.bytes.size + 21 ∧
      out.pc = (aeadRoutine mode).address base + BitVec.ofNat 64 (dataOffset mode) ∧
      AeadAuthenticated base mode call block ciphertext (aadPart call block) out ∧ AeadAadTrace call events := by
  let id := aadCall mode
  let program := aeadRoutine mode
  let work := runDecoded aeadAadArgs s
  let metadata := aeadAadRegion call.cpu call.aad
  let address := call.cpu.readReg64 .x3 + BitVec.ofNat 64 call.aad.offset
  have aad : s.readReg64 .x22 = call.cpu.readReg64 .x3 := ready.regs ⟨3, by decide⟩
  have encoded : EncodedByteList s.mem (call.cpu.readReg64 .x3) call.aad :=
    call.aadEncoding.preserved call.aadLayout (Nat.le_refl _) call.aad_extent
      (ready.inputs_kept accepts metadata (by simp [metadata, aeadInputRegions]))
  have offset : s.mem.canRead (s.readReg64 .x22 + 8#64) 8 = true := by
    rw [aad]
    exact prior.keeps_read _ _ (call.aad_canRead 8 8 (by decide))
  have count : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true := by
    rw [aad]
    exact prior.keeps_read _ _ (call.aad_canRead 16 8 (by decide))
  obtain ⟨ctrlLow, ctrlHigh⟩ := aead_control_canWrite call prior ready.stack
  obtain ⟨a0, a1, a2, mem, stack, moved, live⟩ := aead_aad_args_effect s offset count ctrlLow ctrlHigh
  have root : program ∈ aeadRoutines mode := by simp [program, aeadRoutines]
  obtain ⟨setup, prep, body⟩ := prior.fragment (r := program) (aead_aad_checked mode) ready.pc
    (call.code program root) (live.trans ready.live)
  have pc : work.pc = id.site.caller.address base + BitVec.ofNat 64 id.site.offset := by
    rw [moved, ready.pc, BitVec.add_assoc, (aad_site mode).2.2, (aad_site mode).1]
  have site := prep.callReady call id pc (live.trans ready.live)
    (by rw [(aad_site mode).1]; exact root)
    (by change (aadCall mode).site.callee ∈ aeadRoutines mode; simp [(aad_site mode).2.1, aeadRoutines])
  have padded := ready.accumulator.keep_control ready.stack mem
  have ctrl : work.readReg64 .x2 = work.sp := a2.trans stack.symm
  have pad : blocksPadWord (id.enter work) = 1#64 := aead_control_pad a2 mem
  have source : work.readReg64 .x1 = address := by
    rw [a1, aad, cipherInputs, encoded.offset]
  have bytes : blocksInputCount (id.enter work) = call.aad.bytes.size := by
    rw [blocksInputCount, aead_control_count a2 mem, aeadAadCount, aad, encoded.count, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt call.aad_count_fits]
  let payload := aeadBytesRegion (call.cpu.readReg64 .x3) call.aad
  have fits := payload_extent call.aad_extent call.aadLayout
  have read (i w : Nat) (hi : i + w ≤ call.aad.bytes.size) :
      work.mem.canRead (address + BitVec.ofNat 64 i) w = true :=
    prep.keeps_read _ _ (caller_region_read _ _ fits
      (call.inputRead payload (by simp [payload, aeadReadRegions])) i w hi)
  have away (i : Nat) (hi : i < call.aad.bytes.size) :
      464 ≤ (address + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat := by
    apply caller_outside_delta _ call.stackExtent
    intro overlap
    apply call.stackInputs metadata (by simp [metadata, aeadInputRegions]) _
    refine ⟨overlap, ?_⟩
    dsimp only [address]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.aad_extent _ (by
      change call.aad.offset + i < call.aad.size
      obtain ⟨_, _, _, _⟩ := call.aadLayout
      omega)
  have apart (i : Nat) (hi : i < call.aad.bytes.size) :
      16 ≤ (address + BitVec.ofNat 64 i - aeadAbsorbFloor call.cpu).toNat :=
    (absorb_outside call _ ((by decide : 368 ≤ 464).trans (away i hi))).1
  have sp : work.sp = aeadWorkspace call.cpu := stack.trans ready.stack
  have aPtr : work.readReg64 .x0 = aeadStatePtr call.cpu := a0.trans (congrArg (· + 64#64) ready.stack)
  obtain ⟨out, pass, run, returned, cost, post, keep, nested⟩ :=
    aead_absorb_call call prep id site (aad_site mode).2.1 padded sp aPtr source ctrl bytes pad read apart
  have addr (i : Fin 7) := (checked_helper_reg returned i).trans (mac_args_keeps _ s i (.inl rfl))
  have data : messageAt work.mem address call.aad.bytes.size = call.aad.bytes := by
    trans messageAt s.mem address call.aad.bytes.size
    · apply messageAt_congr
      intro i hi
      rw [mem]
      apply read8_of_cell
      apply aead_control_outside
      rw [ready.stack]
      exact aead_control_away _ _ ((by decide : 224 ≤ 464).trans (away i hi))
    · exact aead_encoded_message encoded
  have unchanged (p : Word) (away : 368 ≤ (p - (aeadStack call.cpu).base).toNat) :
      out.mem.cells p = s.mem.cells p := by
    have clearance := absorb_outside call p away
    refine (keep p clearance.1 clearance.2).trans ?_
    rw [mem, ready.stack]
    exact aead_control_outside _ _ _ _ (aead_control_away _ _ (by omega))
  refine ⟨out, setup ++ pass, by simpa only [List.append_assoc] using run, ?_,
    returned.returns.trans (aad_resume mode base), ⟨returned.sp.trans sp, returned.replay.final_running,
      fun i => (addr ⟨i.val, by have := i.isLt; omega⟩).trans (ready.regs i),
      (congrArg BitVec.toNat (addr ⟨5, by decide⟩)).trans ready.count,
      (addr ⟨6, by decide⟩).trans ready.pointer, ready.key, ?_, ready.size, ?_,
      ready.sealReference, ready.openPacket, ?_, fun p h c => (unchanged p (by omega)).trans (ready.frame p h c)⟩, ?_⟩
  · rw [List.length_append, body.event_count]
    change 8 + pass.length ≤ _
    omega
  · rw [data] at post
    exact post
  · rw [ready.bytes]
    simp only [messageAt_size]
    apply messageAt_congr
    intro i hi
    have inside : i < cipherLength call := by
      change i < mode.ciphertextSize call.text.bytes
      rw [← ready.size]
      exact hi
    exact read8_of_cell _ ((unchanged _ ((by decide : 368 ≤ 464).trans (cipher_off_stack call accepts i inside))).symm)
  · intro i hi
    dsimp only
    rw [unchanged _ (by rw [saved_dist _ _ hi]; omega)]
    exact ready.saved i hi

  · exact ⟨pass, by rw [body.decoded_events, aad_arg_events s offset count ctrlLow ctrlHigh, ready.pc, ready.stack, aad],
      nested.blocks_trace site (aad_site mode).2.1 sp aPtr source bytes
        ((id.gpr work 2#5 (by decide)).trans (a2.trans ready.stack))⟩

end Crypto.Poly1305.ARM64
