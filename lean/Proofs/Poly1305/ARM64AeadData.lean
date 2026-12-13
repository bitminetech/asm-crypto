import Proofs.Poly1305.ARM64AeadCipher

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (copy_offset_distance regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells savedRegister stack_mask)
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.ARM64 (memoryBuffer xorCounterAddress xorCountAddress)

def ciphertextAddr (s : Arm64.State) (text : Crypto.Reference.ByteList) (mode : AeadMode) : Word :=
  match mode with
  | .seal => (aeadOutputPayload s 0 0).base
  | .openPacket => (aeadInputPayload s text 0).base

def aadCall : AeadMode → CallId
  | .seal => .sealAad
  | .openPacket => .openAad

def aadOffset : AeadMode → Nat
  | .seal => 0xa4
  | .openPacket => 0x88

theorem aead_saved_keeps {i : Nat} (lo : 19 ≤ i) (hi : i ≤ 28) :
    savedRegister (i - 17) = .gpr (BitVec.ofNat 5 i) := by
  unfold savedRegister
  rw [if_neg (by omega), if_neg (by omega), show 17 + (i - 17) = i by omega]

private theorem setup_keeps (ops : List Arm64.Instr) (s : Arm64.State) (i : Fin 6)
    (which : ops = sealCipherArgs ∨ ops = openCiphertext) :
    (runDecoded ops s).readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
  have check : ∀ j : Fin 6, (sealCipherArgs ++ openCiphertext).all (fun ins =>
      (Crypto.Keccak256.ARM64.destinations ins).all fun r => decide (r ≠ .gpr (BitVec.ofNat 5 (19 + j.val)))) = true := by decide +kernel
  rcases which with rfl | rfl
  all_goals
    apply preserves_arguments
    · decide +kernel
    · intro op hit
      have present : op ∈ sealCipherArgs ++ openCiphertext := by simp [hit]
      intro written
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (check i) op present) _ written) rfl

theorem AeadKeyState.saved_argument {base mode call block s}
    (state : AeadKeyState base mode call block s) (i : Fin 5) :
    s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      call.cpu.readReg64 (.gpr (BitVec.ofNat 5 i.val)) := state.regs i

theorem AeadCipherResult.gpr {origin mode text key nonce s out}
    (result : AeadCipherResult origin mode text key nonce s out) (i : Fin 10) :
    out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
  let idx : Fin 12 := ⟨i.val + 2, by have := i.isLt; omega⟩
  have h := result.saved idx
  have same : idx.val = 19 + i.val - 17 := by dsimp [idx]; omega
  rcases h with saved | bad
  · rw [same, aead_saved_keeps (by omega) (by have := i.isLt; omega)] at saved
    exact saved
  · change i.val + 2 = 1 at bad
    omega

structure CiphertextReady (base : Word) (mode : AeadMode) (call : AeadInvocation base mode)
    (block : Arm64.Memory) (ciphertext : ByteArray) (out : Arm64.State) : Prop where
  pc : out.pc = (aeadRoutine mode).address base + BitVec.ofNat 64 (aadOffset mode)
  stack : out.sp = aeadWorkspace call.cpu
  live : out.status = .Running
  regs : ∀ i : Fin 5, out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
    call.cpu.readReg64 (.gpr (BitVec.ofNat 5 i.val))
  count : (out.readReg64 .x24).toNat = mode.ciphertextSize call.text.bytes
  pointer : out.readReg64 .x25 = ciphertextAddr call.cpu call.text mode
  key : readBytes block (aeadWorkspace call.cpu) 32 = EthLib.Cryptography.ChaCha20Poly1305.poly1305Key call.key call.nonce
  accumulator : AeadAccumulator call.cpu (aeadKeyWords call.cpu block) 0 out
  size : ciphertext.size = mode.ciphertextSize call.text.bytes
  bytes : ciphertext = messageAt out.mem (ciphertextAddr call.cpu call.text mode) ciphertext.size
  sealReference : mode = .seal → Crypto.Reference.chacha20Xor call.key 1 call.nonce call.text.bytes = .ok ciphertext
  openPacket : mode = .openPacket → ciphertext = call.text.bytes.extract 0 (mode.ciphertextSize call.text.bytes)
  saved : AeadSavedFrame call.cpu out.mem
  frame : ∀ p, 464 ≤ (p - (aeadStack call.cpu).base).toNat →
    (mode = .seal → mode.ciphertextSize call.text.bytes ≤ (p - ciphertextAddr call.cpu call.text mode).toNat) →
    out.mem.cells p = call.cpu.mem.cells p

private theorem state_outside_xor (s : Arm64.State) (i : Nat) (hi : i < 64) :
    208 ≤ (aeadStatePtr s + BitVec.ofNat 64 i - (aeadStack s).base).toNat := by
  rw [aead_state_address, BitVec.add_assoc, address_delta]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

private theorem open_bytes {base} {s : Arm64.State} (call : AeadInvocation base .openPacket)
    (unchanged : ∀ p, 464 ≤ (p - (aeadStack call.cpu).base).toNat → s.mem.cells p = call.cpu.mem.cells p) :
    messageAt s.mem (ciphertextAddr call.cpu call.text .openPacket) (AeadMode.openPacket.ciphertextSize call.text.bytes) =
      call.text.bytes.extract 0 ((.openPacket : AeadMode).ciphertextSize call.text.bytes) := by
  exact input_slice_bytes call unchanged

theorem xor_state_kept {base s out} (call : AeadInvocation base .seal)
    (accepts : gatesRead .seal call.text.bytes.size call.capacity = none)
    (result : AeadCipherResult call.cpu .seal call.text.bytes call.key call.nonce s out)
    (p : Word) (i : Nat) (hi : i < 64) (addr : p = aeadStatePtr call.cpu + BitVec.ofNat 64 i) :
    out.mem.cells p = s.mem.cells p := by
  apply result.frame p (by rw [addr]; exact state_outside_xor _ _ hi)
  have space := (aead_accepted accepts).2
  have fits : 24 + call.text.bytes.size ≤ call.capacity := by
    change 40 + call.text.bytes.size ≤ call.capacity at space
    omega
  let output := aeadOutputPayload call.cpu call.capacity call.text.bytes.size
  have stack : (aeadStack call.cpu).Contains p := by
    rw [addr, aead_state_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.stackExtent (272 + i) (by change 272 + i < 464; omega)
  exact caller_outside_delta output (regionSlice_valid _ 24 _ call.outputExtent fits) p fun h =>
    call.stackOutput _ ⟨stack, regionSlice_inside _ 24 _ call.outputExtent fits p h⟩

def ciphertextSetupEvents {base mode} (call : AeadInvocation base mode) : List InstructionObservation :=
  match mode with
  | .seal => stepEvents (LinkedRoutine.seal.address base + 0x74#64) (aeadWorkspace call.cpu)
      [[], [], [], [], [⟨true, aeadWorkspace call.cpu + 128#64, 4⟩], [],
        traceReads (call.cpu.readReg64 .x2) [8#64], [],
        traceWrites (aeadWorkspace call.cpu) [136#64], [], []]
  | .openPacket => stepEvents (LinkedRoutine.openPacket.address base + 0x80#64) (aeadWorkspace call.cpu)
      [traceReads (call.cpu.readReg64 .x2) [8#64], []]

def CiphertextSetupTrace {base mode} (call : AeadInvocation base mode) (events : List InstructionObservation) : Prop :=
  match mode with
  | .seal => ∃ cipher, events = ciphertextSetupEvents call ++ cipher ∧ AeadXorTrace call .sealCipher cipher
  | .openPacket => events = ciphertextSetupEvents call

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10500000 in
theorem aead_seal_cipher {base s first block} (call : AeadInvocation base .seal)
    (prior : AeadReplay base call.cpu first s) (ready : AeadKeyState base .seal call block s)
    (accepts : gatesRead .seal call.text.bytes.size call.capacity = none) :
    ∃ out events ciphertext, AeadReplay base call.cpu (first ++ events) out ∧
      events.length ≤ 40 + 1515 * ((call.text.bytes.size + 63) / 64) ∧ CiphertextReady base .seal call block ciphertext out ∧ CiphertextSetupTrace call events := by
  have textPointer : s.readReg64 .x21 = call.cpu.readReg64 .x2 := ready.regs ⟨2, by decide⟩
  have p19 : s.readReg64 .x19 = (aeadKey call.cpu).base := ready.regs ⟨0, by decide⟩
  have p20 : s.readReg64 .x20 = (aeadNonce call.cpu).base := ready.regs ⟨1, by decide⟩
  have p23 : s.readReg64 .x23 = call.cpu.readReg64 .x4 := ready.regs ⟨4, by decide⟩
  have offsetRead : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true := by
    rw [textPointer]
    exact prior.keeps_read _ _ (call.text_canRead 8 8 (by decide))
  have align : s.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [ready.sp, aeadWorkspace, stack_mask _ (aead_frame_aligned _ call.stackAlign 256 (by decide))]
    rfl
  have counter : s.mem.canWrite (s.sp + 128#64) 4 = true := by
    rw [ready.sp, aead_workspace, BitVec.add_assoc]
    exact (prior.keeps_write _ _).trans (call.stack_canWrite 336 4 (by decide))
  have countGrant : s.mem.canWrite (s.sp + 136#64) 8 = true := by
    rw [ready.sp, aead_workspace, BitVec.add_assoc]
    exact (prior.keeps_write _ _).trans (call.stack_canWrite 344 8 (by decide))
  have offsetStable : (s.mem.write32 (s.sp + 128#64) 1#32).read64 (s.readReg64 .x21 + 8#64) =
      s.mem.read64 (s.readReg64 .x21 + 8#64) := by
    apply read64_eq_of_cells
    intro i
    rw [ready.sp, textPointer, aead_workspace, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply write32_cells_outside
    have member : aeadTextRegion call.cpu call.text ∈ aeadInputRegions call.cpu call.text call.aad := by
      simp [aeadInputRegions]
    have inside := caller_region_contains_offset _ (call.extent _ member) (8 + i.val) (by
      have header := call.textLayout.1
      have full := call.textLayout.2.2.1
      have fit := i.isLt
      change 8 + i.val < call.text.size
      omega)
    rw [BitVec.ofNat_add] at inside
    have apart : ¬(aeadStack call.cpu).Contains _ := fun clash => call.stackInputs _ member _ ⟨clash, inside⟩
    have far := caller_outside_delta _ call.stackExtent _ apart
    change 464 ≤ (call.cpu.readReg64 .x2 + (8#64 + BitVec.ofNat 64 i.val) - (aeadStack call.cpu).base).toNat at far
    rw [copy_offset_distance _ _ 336 (by omega)]
    omega
  obtain ⟨key, nonce, one, src, count, target, p25, memory, stack, next, live⟩ :=
    seal_cipher_args_effect s align counter countGrant offsetRead offsetStable
  let work := runDecoded sealCipherArgs s
  have args : AeadBufferArgs call.cpu call.text call.text.bytes.size work := by
    refine ⟨stack.trans ready.sp, key.trans p19, nonce.trans p20, ?_, ?_, ?_, ?_, ?_, ?_, live.trans ready.live⟩
    · change work.readReg64 .x2 = _
      rw [one, stack]
    · rw [src, textPointer, cipherInputs, (call.text_unchanged ready.frame).offset]
      rfl
    · change work.readReg64 .x4 = _
      rw [count, stack]
    · rw [target, p23]
      rfl
    · rw [xorCounterAddress, one, memory, xorArgsMemory_counter]
    · rw [xorCountAddress, count, memory, xorArgsMemory_count]
      exact ready.count
  have pc : s.pc = LinkedRoutine.seal.address base + 0x74#64 := ready.pc
  have root : LinkedRoutine.seal ∈ aeadRoutines .seal := by simp [aeadRoutines, aeadRoutine]
  obtain ⟨prepEvents, prep, body⟩ := prior.fragment (r := .seal) aead_fragments_checked.2.2.2.2.1 pc (call.code .seal root) args.live
  have setup : work.pc = CallId.sealCipher.site.caller.address base + BitVec.ofNat 64 CallId.sealCipher.site.offset := by
    rw [next, pc, BitVec.add_assoc]
    rfl
  have before := prep.callReady call .sealCipher setup args.live root (by simp [CallId.site, aeadRoutines])
  have marshal_frame (p : Word) (before : (p - s.sp).toNat < 128 ∨ 144 ≤ (p - s.sp).toNat) :
      work.mem.cells p = s.mem.cells p := by rw [memory]; exact xorArgsMemory_frame s p before
  have beyond (p : Word) (h : 368 ≤ (p - (aeadStack call.cpu).base).toNat) :
      work.mem.cells p = s.mem.cells p := by
    apply marshal_frame
    apply Or.inr
    rw [ready.sp, aead_workspace, copy_offset_distance _ _ 208 (by omega)]
    omega
  have remains (p : Word) (h : 464 ≤ (p - (aeadStack call.cpu).base).toNat) :
      work.mem.cells p = call.cpu.mem.cells p := (beyond p (by omega)).trans (ready.frame p h)
  obtain ⟨out, cipherEvents, run, returned, actual, cost, trace⟩ :=
    aead_xor call prep .sealCipher before rfl accepts args remains
  let ciphertext := messageAt out.mem (ciphertextAddr call.cpu call.text .seal) call.text.bytes.size
  have result : Crypto.Reference.chacha20Xor call.key 1 call.nonce call.text.bytes = .ok ciphertext := by
    have eq := actual.reference
    change Crypto.Reference.chacha20Xor call.key 1 call.nonce (call.text.bytes.extract 0 call.text.bytes.size) = _ at eq
    simpa only [ByteArray.extract_zero_size] using eq
  have keep (i : Fin 6) : out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) :=
    (actual.gpr ⟨i.val, by have := i.isLt; omega⟩).trans (setup_keeps _ s i (Or.inl rfl))
  have acc : AeadAccumulator call.cpu (aeadKeyWords call.cpu block) 0 work := by
    have word (i : Nat) (hi : i < 8) :
        work.mem.read64 (aeadStatePtr call.cpu + BitVec.ofNat 64 (8 * i)) =
          s.mem.read64 (aeadStatePtr call.cpu + BitVec.ofNat 64 (8 * i)) := by
      apply read64_eq_of_cells
      intro j
      apply marshal_frame
      apply Or.inl
      rw [ready.sp, aeadStatePtr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [BitVec.add_comm (aeadWorkspace call.cpu), BitVec.add_sub_cancel, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
      have fit := j.isLt
      omega
    refine ⟨fun i lo hi => (word i hi).trans (ready.accumulator.initialKey i lo hi), ?_, ready.accumulator.reduced⟩
    have first := word 0 (by decide)
    rw [show (BitVec.ofNat 64 (8 * 0)) = 0#64 from rfl, BitVec.add_zero] at first
    rw [stateAccumulator, first, word 1 (by decide), word 2 (by decide)]
    exact ready.accumulator.exactValue
  have carries : AeadAccumulator call.cpu (aeadKeyWords call.cpu block) 0 out := by
    have same (i : Nat) (hi : i < 8) :
        out.mem.read64 (aeadStatePtr call.cpu + BitVec.ofNat 64 (8 * i)) =
        work.mem.read64 (aeadStatePtr call.cpu + BitVec.ofNat 64 (8 * i)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact xor_state_kept call accepts actual _ (8 * i + j.val) (by have := j.isLt; omega) rfl
    refine ⟨fun i lo hi => (same i hi).trans (acc.initialKey i lo hi), ?_, acc.reduced⟩
    have zero : out.mem.read64 (aeadStatePtr call.cpu) = work.mem.read64 (aeadStatePtr call.cpu) := by
      have h := same 0 (by decide)
      change out.mem.read64 (aeadStatePtr call.cpu + 0#64) = work.mem.read64 (aeadStatePtr call.cpu + 0#64) at h
      simpa only [BitVec.add_zero] using h
    rw [stateAccumulator, zero]
    have one : out.mem.read64 (aeadStatePtr call.cpu + 8#64) = work.mem.read64 (aeadStatePtr call.cpu + 8#64) := same 1 (by decide)
    have two : out.mem.read64 (aeadStatePtr call.cpu + 16#64) = work.mem.read64 (aeadStatePtr call.cpu + 16#64) := same 2 (by decide)
    rw [one, two]
    exact acc.exactValue
  have x25 : out.readReg64 .x25 = ciphertextAddr call.cpu call.text .seal :=
    (actual.gpr ⟨6, by decide⟩).trans (p25.trans (congrArg (· + 24#64) p23))
  refine ⟨out, prepEvents ++ cipherEvents, ciphertext, by simpa only [List.append_assoc] using run, ?_,
    ⟨returned, actual.stack, actual.live, fun i => (keep ⟨i.val, by have := i.isLt; omega⟩).trans (ready.regs i),
      (congrArg BitVec.toNat (keep ⟨5, by decide⟩)).trans ready.count, x25, ready.key, carries,
      messageAt_size _ _ _, ?_, (fun _ => result), (fun h => by cases h), ?_, ?_⟩, ?_⟩
  · rw [List.length_append, body.event_count]
    have exactPrep : sealCipherArgs.length = 11 := by decide
    rw [exactPrep]
    change cipherEvents.length ≤ 29 + 1515 * ((call.text.bytes.size + 63) / 64) at cost
    omega
  · simp only [ciphertext, messageAt_size]
  · intro i hi
    let p := (aeadStack call.cpu).base + BitVec.ofNat 64 (368 + i)
    have belongs := caller_region_contains_offset (aeadStack call.cpu) call.stackExtent (368 + i) (by change 368 + i < 464; omega)
    have limit := (aead_accepted accepts).2
    have fits : 24 + call.text.bytes.size ≤ call.capacity := by
      change 40 + call.text.bytes.size ≤ call.capacity at limit
      omega
    let target := aeadOutputPayload call.cpu call.capacity call.text.bytes.size
    have away : call.text.bytes.size ≤ (p - (aeadOutputPayload call.cpu 0 0).base).toNat :=
      caller_outside_delta target (regionSlice_valid _ 24 _ call.outputExtent fits) p (fun h =>
        call.stackOutput _ ⟨belongs, regionSlice_inside _ 24 _ call.outputExtent fits _ h⟩)
    have d : 208 ≤ (p - (aeadStack call.cpu).base).toNat := by dsimp only [p]; rw [saved_dist _ _ hi]; omega
    change out.mem.cells p = _
    rw [actual.frame p d away, beyond p (by dsimp only [p]; rw [saved_dist _ _ hi]; omega)]
    exact ready.saved i hi
  · intro p away unused
    exact (actual.frame p (by omega) (unused rfl)).trans (remains p away)

  · exact ⟨cipherEvents, by rw [body.decoded_events, seal_cipher_arg_events s align counter countGrant offsetRead, pc, ready.sp, textPointer]; rfl,
      trace⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem aead_open_ciphertext {base s first block} (call : AeadInvocation base .openPacket)
    (prior : AeadReplay base call.cpu first s) (ready : AeadKeyState base .openPacket call block s) :
    ∃ out events ciphertext, AeadReplay base call.cpu (first ++ events) out ∧
      events.length = 2 ∧ CiphertextReady base .openPacket call block ciphertext out ∧ CiphertextSetupTrace call events := by
  have textPointer : s.readReg64 .x21 = call.cpu.readReg64 .x2 := ready.regs ⟨2, by decide⟩
  have read : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true := by
    rw [textPointer]
    exact prior.keeps_read _ _ (call.text_canRead 8 8 (by decide))
  obtain ⟨pointer, mem, stack, pc, live⟩ := open_ciphertext_effect s read
  let work := runDecoded openCiphertext s
  have readyPC : s.pc = LinkedRoutine.openPacket.address base + 0x80#64 := ready.pc
  obtain ⟨events, run, path⟩ := prior.fragment (r := .openPacket) aead_fragments_checked.2.2.2.2.2.1 readyPC
    (call.code .openPacket (by simp [aeadRoutines, aeadRoutine])) (live.trans ready.live)
  let n := (AeadMode.openPacket).ciphertextSize call.text.bytes
  let ciphertext := messageAt work.mem (ciphertextAddr call.cpu call.text .openPacket) n
  have frame (p : Word) (h : 464 ≤ (p - (aeadStack call.cpu).base).toNat) :
      work.mem.cells p = call.cpu.mem.cells p := by rw [mem]; exact ready.frame p h
  refine ⟨work, events, ciphertext, run, path.event_count, ⟨?_, stack.trans ready.sp, live.trans ready.live,
    fun i => (setup_keeps _ s ⟨i.val, by have := i.isLt; omega⟩ (Or.inr rfl)).trans (ready.regs i),
    (congrArg BitVec.toNat (setup_keeps _ s ⟨5, by decide⟩ (Or.inr rfl))).trans ready.count,
    ?_, ready.key, ready.accumulator.keep_memory mem, messageAt_size _ _ _, ?_,
    (fun h => by cases h), (fun _ => open_bytes call frame), (by rw [mem]; exact ready.saved),
    (fun p h _ => frame p h)⟩, ?_⟩
  · rw [pc, readyPC, BitVec.add_assoc]
    rfl
  · rw [pointer, textPointer, cipherInputs, (call.text_unchanged ready.frame).offset]
    rfl
  · simp only [ciphertext, messageAt_size]

  · change events = ciphertextSetupEvents call
    rw [path.decoded_events, open_ciphertext_events s read, readyPC, ready.sp, textPointer]
    rfl

end Crypto.Poly1305.ARM64
