import Proofs.Poly1305.ARM64AeadLengthBlock

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (copy_offset_distance regionSlice regionSlice_valid regionSlice_inside regionSlice_subset)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)

def cipherPart {base mode} (call : AeadInvocation base mode) (block : Arm64.Memory) (ciphertext : ByteArray) : Nat :=
  let key := aeadKeyWords call.cpu block
  nativeAbsorb (initWord key 3).toNat (initWord key 4).toNat (aadPart call block) (messageChunks ciphertext) true

def lengthsCall : AeadMode → CallId
  | .seal => .sealLengths
  | .openPacket => .openLengths

def lengthsOffset : AeadMode → Nat
  | .seal => 0xdc
  | .openPacket => 0xcc

def aeadEmitOffset : AeadMode → Nat
  | .seal => 0x108
  | .openPacket => 0xf8

theorem aead_data_checked (mode : AeadMode) :
    checkStraightLine (routineImage (aeadRoutine mode).bytes) (dataOffset mode) aeadDataArgs = true := by
  cases mode
  · exact aead_fragments_checked.2.2.2.2.2.2.2.2.1
  · exact aead_fragments_checked.2.2.2.2.2.2.2.2.2.1

theorem aead_lengths_checked (mode : AeadMode) :
    checkStraightLine (routineImage (aeadRoutine mode).bytes) (lengthsOffset mode) aeadLengthsArgs = true := by
  cases mode
  · exact aead_fragments_checked.2.2.2.2.2.2.2.2.2.2.1
  · exact aead_fragments_checked.2.2.2.2.2.2.2.2.2.2.2.1

theorem data_site (mode : AeadMode) :
    (dataCall mode).site.caller = aeadRoutine mode ∧ (dataCall mode).site.callee = .absorb ∧
    BitVec.ofNat 64 (dataOffset mode) + 28#64 = BitVec.ofNat 64 (dataCall mode).site.offset := by
  cases mode <;> exact ⟨rfl, rfl, rfl⟩

theorem lengths_site (mode : AeadMode) :
    (lengthsCall mode).site.caller = aeadRoutine mode ∧ (lengthsCall mode).site.callee = .absorb ∧
    BitVec.ofNat 64 (lengthsOffset mode) + 40#64 = BitVec.ofNat 64 (lengthsCall mode).site.offset := by
  cases mode <;> exact ⟨rfl, rfl, rfl⟩

theorem data_resume (mode : AeadMode) (base : Word) :
    (dataCall mode).resume base = (aeadRoutine mode).address base + BitVec.ofNat 64 (lengthsOffset mode) := by
  cases mode <;> rfl

theorem lengths_resume (mode : AeadMode) (base : Word) :
    (lengthsCall mode).resume base = (aeadRoutine mode).address base + BitVec.ofNat 64 (aeadEmitOffset mode) := by
  cases mode <;> rfl

theorem AeadAuthenticated.advance {base mode call block ciphertext acc acc' s out}
    (state : AeadAuthenticated base mode call block ciphertext acc s)
    (accepts : gatesRead mode call.text.bytes.size call.capacity = none)
    (stack : out.sp = s.sp) (live : out.status = .Running)
    (regs : ∀ i : Fin 7, out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))))
    (memory : ∀ p, 368 ≤ (p - (aeadStack call.cpu).base).toNat → out.mem.cells p = s.mem.cells p)
    (next : AeadAccumulator call.cpu (aeadKeyWords call.cpu block) acc' out) :
    AeadAuthenticated base mode call block ciphertext acc' out := by
  refine ⟨stack.trans state.stack, live, fun i => (regs ⟨i.val, by have := i.isLt; omega⟩).trans (state.regs i),
    (congrArg BitVec.toNat (regs ⟨5, by decide⟩)).trans state.count, (regs ⟨6, by decide⟩).trans state.pointer,
    state.key, next, state.size, ?_, state.sealReference, state.openReference,
    ?_, fun p h w => (memory p (by omega)).trans (state.frame p h w)⟩
  · conv_lhs => rw [state.bytes]
    apply messageAt_congr
    intro i hi
    rw [state.size] at hi
    exact read8_of_cell _ ((memory _ ((by decide : 368 ≤ 464).trans (cipher_off_stack call accepts i hi))).symm)
  · intro i hi
    dsimp only
    rw [memory _ (by rw [saved_dist _ _ hi]; omega)]
    exact state.saved i hi

theorem AeadAuthenticated.inputs_kept {base mode call block ciphertext acc out}
    (ready : AeadAuthenticated base mode call block ciphertext acc out)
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

theorem ciphertext_canRead {base mode t events} (call : AeadInvocation base mode)
    (run : AeadReplay base call.cpu events t) (accepts : gatesRead mode call.text.bytes.size call.capacity = none)
    (i w : Nat) (fit : i + w ≤ cipherLength call) :
    t.mem.canRead (ciphertextAddr call.cpu call.text mode + BitVec.ofNat 64 i) w = true := by
  apply run.keeps_read
  cases mode
  · have extent := (call.cipher_output_valid accepts).1
    have cap := (aead_accepted accepts).2
    change 40 + call.text.bytes.size ≤ call.capacity at cap
    apply caller_region_read _ (authenticatedSource call) extent _ i w fit
    intro p hit
    have offset : (authenticatedSource call).base.toNat ≤ p.toNat ∧
      p.toNat < (authenticatedSource call).base.toNat + call.text.bytes.size := hit
    let j := p.toNat - (authenticatedSource call).base.toNat
    have jFit : j < call.text.bytes.size := by dsimp only [j]; omega
    have byte := call.ciphertextRead rfl cap j jFit
    have addr : p = (authenticatedSource call).base + BitVec.ofNat 64 j := by
      have n := p.isLt
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
      have sum : (authenticatedSource call).base.toNat + j = p.toNat := by dsimp only [j]; omega
      rw [sum, Nat.mod_eq_of_lt n]
    rw [addr]
    exact byte
  · let region := aeadBytesRegion (call.cpu.readReg64 .x2) call.text
    have valid := payload_extent call.text_extent call.textLayout
    exact caller_region_read _ region valid (call.inputRead region (by simp [region, aeadReadRegions])) i w
      (fit.trans (Nat.sub_le _ _))

structure AeadDataTrace {base mode} (call : AeadInvocation base mode) (events : List InstructionObservation) : Prop where
  trace : ∃ tail,
    events = stepEvents ((aeadRoutine mode).address base + BitVec.ofNat 64 (dataOffset mode))
      (aeadWorkspace call.cpu) [[], [], [], [], [], traceWrites (aeadWorkspace call.cpu) [0#64, 8#64], []] ++ tail ∧
    HelperTrace base (dataCall mode) ⟨aeadWorkspace call.cpu, aeadStatePtr call.cpu,
      ciphertextAddr call.cpu call.text mode, cipherLength call, aeadWorkspace call.cpu⟩ tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem aead_absorb_ciphertext {base mode block ciphertext s first} (call : AeadInvocation base mode)
    (prior : AeadReplay base call.cpu first s) (ready : AeadAuthenticated base mode call block ciphertext (aadPart call block) s)
    (pc : s.pc = (aeadRoutine mode).address base + BitVec.ofNat 64 (dataOffset mode))
    (accepts : gatesRead mode call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay base call.cpu (first ++ events) out ∧ events.length ≤ 90 * cipherLength call + 20 ∧
      out.pc = (aeadRoutine mode).address base + BitVec.ofNat 64 (lengthsOffset mode) ∧
      AeadAuthenticated base mode call block ciphertext (cipherPart call block ciphertext) out ∧ AeadDataTrace call events := by
  let id := dataCall mode
  let program := aeadRoutine mode
  let work := runDecoded aeadDataArgs s
  obtain ⟨ctrlLow, ctrlHigh⟩ := aead_control_canWrite call prior ready.stack
  obtain ⟨a0, a1, a2, mem, stack, moved, live⟩ := aead_data_args_effect s ctrlLow ctrlHigh
  have root : program ∈ aeadRoutines mode := by simp [program, aeadRoutines]
  obtain ⟨setup, prep, body⟩ := prior.fragment (r := program) (aead_data_checked mode) pc
    (call.code program root) (live.trans ready.live)
  have atCall : work.pc = id.site.caller.address base + BitVec.ofNat 64 id.site.offset := by
    rw [moved, pc, BitVec.add_assoc, (data_site mode).2.2, (data_site mode).1]
  have site := prep.callReady call id atCall (live.trans ready.live)
    (by rw [(data_site mode).1]; exact root)
    (by change (dataCall mode).site.callee ∈ aeadRoutines mode; simp [(data_site mode).2.1, aeadRoutines])
  have sp : work.sp = aeadWorkspace call.cpu := stack.trans ready.stack
  have padded := ready.accumulator.keep_control ready.stack mem
  have ctrl := a2.trans stack.symm
  have count : blocksInputCount (id.enter work) = cipherLength call :=
    (congrArg BitVec.toNat (aead_control_count a2 mem)).trans ready.count
  have pad : blocksPadWord (id.enter work) = 1#64 := aead_control_pad a2 mem
  have arg0 := a0.trans (congrArg (· + 64#64) ready.stack)
  obtain ⟨out, pass, run, returned, cost, post, keep, nested⟩ :=
    aead_absorb_call call prep id site (data_site mode).2.1 padded sp arg0 (a1.trans ready.pointer)
      ctrl count pad (fun i w fit => ciphertext_canRead call prep accepts i w fit)
      (fun i hi => (absorb_outside call _ ((by decide : 368 ≤ 464).trans (cipher_off_stack call accepts i hi))).1)
  have regs (i : Fin 7) := (checked_helper_reg returned i).trans (mac_args_keeps _ s i (.inr (.inl rfl)))
  have carried : messageAt work.mem (ciphertextAddr call.cpu call.text mode) (cipherLength call) = ciphertext := by
    trans messageAt s.mem (ciphertextAddr call.cpu call.text mode) (cipherLength call)
    · apply messageAt_congr
      intro i hi
      rw [mem, ready.stack]
      apply read8_of_cell
      exact aead_control_outside _ _ _ _ (aead_control_away _ _
        ((by decide : 224 ≤ 464).trans (cipher_off_stack call accepts i hi)))
    · rw [← ready.size]
      exact ready.bytes.symm
  have cleared (p : Word) (away : 368 ≤ (p - (aeadStack call.cpu).base).toNat) :
      out.mem.cells p = s.mem.cells p := by
    have allowed := absorb_outside call p away
    refine (keep p allowed.1 allowed.2).trans ?_
    rw [mem, ready.stack]
    exact aead_control_outside _ _ _ _ (aead_control_away _ _ (by omega))
  refine ⟨out, setup ++ pass, by simpa only [List.append_assoc] using run, ?_,
    returned.returns.trans (data_resume mode base), ready.advance accepts (returned.sp.trans stack)
      returned.replay.final_running regs cleared ?_, ?_⟩
  · rw [List.length_append, body.event_count]
    change 7 + pass.length ≤ _
    omega
  · rw [carried] at post
    exact post
  · exact ⟨pass, by rw [body.decoded_events, data_arg_events s ctrlLow ctrlHigh, pc, ready.stack],
      nested.blocks_trace site (data_site mode).2.1 sp arg0 (a1.trans ready.pointer) count
        ((id.gpr work 2#5 (by decide)).trans (a2.trans ready.stack))⟩

def lengthBlockAddr (s : Arm64.State) : Word := aeadWorkspace s + 128#64

theorem length_block_address (s : Arm64.State) :
    lengthBlockAddr s = (aeadStack s).base + 336#64 := by
  rw [lengthBlockAddr, aead_workspace, BitVec.add_assoc]
  rfl

theorem lengths_away_from_state (s : Arm64.State) (i : Nat) (fits : i < 64) :
    16 ≤ (aeadStatePtr s + BitVec.ofNat 64 i - lengthBlockAddr s).toNat := by
  rw [aeadStatePtr, lengthBlockAddr, BitVec.add_assoc, bv_add_sub_add_left]
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem lengths_away_from_scratch (s : Arm64.State) (i : Nat) (fits : i < 16) :
    16 ≤ (lengthBlockAddr s + BitVec.ofNat 64 i - aeadAbsorbFloor s).toNat := by
  rw [length_block_address, aead_absorb_floor, BitVec.add_assoc, bv_add_sub_add_left]
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

structure AeadLengthsTrace {base mode} (call : AeadInvocation base mode) (events : List InstructionObservation) : Prop where
  trace : ∃ s tail,
    events = Crypto.HMACSHA256.ARM64.decodedEvents aeadLengthsArgs s ++ tail ∧
    s.pc = (aeadRoutine mode).address base + BitVec.ofNat 64 (lengthsOffset mode) ∧
    s.sp = aeadWorkspace call.cpu ∧ s.readReg64 .x22 = call.cpu.readReg64 .x3 ∧
    s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true ∧
    s.mem.canWrite (s.sp + 128#64) 8 = true ∧ s.mem.canWrite (s.sp + 136#64) 8 = true ∧
    s.mem.canWrite s.sp 8 = true ∧ s.mem.canWrite (s.sp + 8#64) 8 = true ∧
    HelperTrace base (lengthsCall mode) ⟨aeadWorkspace call.cpu, aeadStatePtr call.cpu, lengthBlockAddr call.cpu, 16,
      aeadWorkspace call.cpu⟩ tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12500000 in
theorem aead_absorb_lengths {base mode block ciphertext s first} (call : AeadInvocation base mode)
    (prior : AeadReplay base call.cpu first s)
    (ready : AeadAuthenticated base mode call block ciphertext (cipherPart call block ciphertext) s)
    (pc : s.pc = (aeadRoutine mode).address base + BitVec.ofNat 64 (lengthsOffset mode))
    (accepts : gatesRead mode call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay base call.cpu (first ++ events) out ∧ events.length ≤ 1451 ∧
      out.pc = (aeadRoutine mode).address base + BitVec.ofNat 64 (aeadEmitOffset mode) ∧
      AeadAuthenticated base mode call block ciphertext
        (aeadAccumulator (initWord (aeadKeyWords call.cpu block) 3).toNat (initWord (aeadKeyWords call.cpu block) 4).toNat
          call.aad.bytes ciphertext) out ∧ AeadLengthsTrace call events := by
  let id := lengthsCall mode
  let program := aeadRoutine mode
  let work := runDecoded aeadLengthsArgs s
  have aad := ready.regs ⟨3, by decide⟩
  have aadAddress : s.readReg64 .x22 = call.cpu.readReg64 .x3 := aad
  have read : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true := by
    rw [aadAddress]
    exact prior.keeps_read _ _ (call.aad_canRead 16 8 (by decide))
  have low : s.mem.canWrite (s.sp + 128#64) 8 = true := by
    rw [ready.stack, ← lengthBlockAddr, length_block_address, prior.keeps_write]
    exact call.stack_canWrite 336 8 (by decide)
  have high : s.mem.canWrite (s.sp + 136#64) 8 = true := by
    rw [ready.stack, aead_workspace, BitVec.add_assoc, prior.keeps_write]
    exact call.stack_canWrite 344 8 (by decide)
  obtain ⟨ctrlLow, ctrlHigh⟩ := aead_control_canWrite call prior ready.stack
  obtain ⟨a0, a1, a2, mem, stack, moved, live⟩ := aead_lengths_args_effect s read low high ctrlLow ctrlHigh
  have root : program ∈ aeadRoutines mode := by simp [program, aeadRoutines]
  obtain ⟨setup, prep, body⟩ := prior.fragment (r := program) (aead_lengths_checked mode) pc
    (call.code program root) (live.trans ready.live)
  have atCall : work.pc = id.site.caller.address base + BitVec.ofNat 64 id.site.offset := by
    rw [moved, pc, BitVec.add_assoc, (lengths_site mode).2.2, (lengths_site mode).1]
  have site := prep.callReady call id atCall (live.trans ready.live)
    (by rw [(lengths_site mode).1]; exact root)
    (by change (lengthsCall mode).site.callee ∈ aeadRoutines mode; simp [(lengths_site mode).2.1, aeadRoutines])
  let words : Nat → Word := fun i => if i = 0 then aeadAadCount s else s.readReg64 .x24
  have written : aeadLengthsMemory s = Crypto.HMACSHA256.ARM64.writeWords s.mem (lengthBlockAddr call.cpu) words 2 := by
    rw [aeadLengthsMemory, ready.stack]
    rfl
  have afterControl (p : Word) (away : 224 ≤ (p - (aeadStack call.cpu).base).toNat) :
      work.mem.cells p = (aeadLengthsMemory s).cells p := by
    rw [mem]
    exact aead_control_outside _ _ _ _ (by rw [ready.stack]; exact aead_control_away _ _ away)
  have blockWord (i : Nat) (hi : i < 2) :
      work.mem.read64 (lengthBlockAddr call.cpu + BitVec.ofNat 64 (8*i)) =
        (aeadLengthsMemory s).read64 (lengthBlockAddr call.cpu + BitVec.ofNat 64 (8*i)) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply afterControl
    rw [length_block_address, BitVec.add_assoc, BitVec.add_assoc, address_delta]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have := j.isLt
    omega
  have intact (i : Nat) (hi : i < 8) :
      work.mem.read64 (aeadStatePtr call.cpu + BitVec.ofNat 64 (8 * i)) =
      s.mem.read64 (aeadStatePtr call.cpu + BitVec.ofNat 64 (8 * i)) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, afterControl, written]
    · exact writeWords_outside _ _ _ 2 _ (lengths_away_from_state _ _ (by have := j.isLt; omega))
    · rw [aead_state_address, BitVec.add_assoc, address_delta]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      have := j.isLt
      omega
  have current : AeadAccumulator call.cpu (aeadKeyWords call.cpu block) (cipherPart call block ciphertext) work := by
    refine ⟨fun i lo hi => (intact i hi).trans (ready.accumulator.initialKey i lo hi), ?_, ready.accumulator.reduced⟩
    have start : work.mem.read64 (aeadStatePtr call.cpu) = s.mem.read64 (aeadStatePtr call.cpu) := by
      have h := intact 0 (by decide)
      change work.mem.read64 (aeadStatePtr call.cpu + 0#64) = s.mem.read64 (aeadStatePtr call.cpu + 0#64) at h
      simpa only [BitVec.add_zero] using h
    rw [stateAccumulator, start, show work.mem.read64 (aeadStatePtr call.cpu + 8#64) = _ from intact 1 (by decide),
      show work.mem.read64 (aeadStatePtr call.cpu + 16#64) = _ from intact 2 (by decide)]
    exact ready.accumulator.exactValue
  have readyRead (i w : Nat) (fit : i + w ≤ 16) :
      work.mem.canRead (lengthBlockAddr call.cpu + BitVec.ofNat 64 i) w = true := by
    rw [length_block_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact prep.keeps_read _ _ (call.stack_canRead (336 + i) w (by omega))
  have count : blocksInputCount (id.enter work) = 16 :=
    congrArg BitVec.toNat (aead_control_count a2 mem)
  have pad : blocksPadWord (id.enter work) = 1#64 := aead_control_pad a2 mem
  obtain ⟨out, pass, run, returned, cost, post, keep, nested⟩ :=
    aead_absorb_call call prep id site (lengths_site mode).2.1 current (stack.trans ready.stack)
      (a0.trans (congrArg (· + 64#64) ready.stack)) (a1.trans (congrArg (· + 128#64) ready.stack))
      (a2.trans stack.symm) count pad readyRead (lengths_away_from_scratch call.cpu)
  have metadata : Crypto.HMACSHA256.EncodedByteList s.mem (call.cpu.readReg64 .x3) call.aad :=
    call.aadEncoding.preserved call.aadLayout (Nat.le_refl _) call.aad_extent
      (ready.inputs_kept accepts (aeadAadRegion call.cpu call.aad) (by simp [aeadInputRegions]))
  have lengthA : aeadAadCount s = BitVec.ofNat 64 call.aad.bytes.size := by rw [aeadAadCount, aadAddress, metadata.count]
  have limit : ciphertext.size < 2 ^ 64 := by
    rw [ready.size]
    have := call.counter
    change cipherLength call ≤ (2 ^ 32 - 1) * 64 at this
    omega
  have lengthC : s.readReg64 .x24 = BitVec.ofNat 64 ciphertext.size := by
    apply BitVec.eq_of_toNat_eq
    rw [ready.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit, ready.size]
  have wordLo : work.mem.read64 (lengthBlockAddr call.cpu) = BitVec.ofNat 64 call.aad.bytes.size := by
    have eq := blockWord 0 (by decide)
    change work.mem.read64 (lengthBlockAddr call.cpu + 0#64) =
      (aeadLengthsMemory s).read64 (lengthBlockAddr call.cpu + 0#64) at eq
    rw [BitVec.add_zero] at eq
    rw [eq, written]
    have h := writeWords_word s.mem (lengthBlockAddr call.cpu) words 2 0 (by decide) (by decide)
    change (Crypto.HMACSHA256.ARM64.writeWords s.mem (lengthBlockAddr call.cpu) words 2).read64
      (lengthBlockAddr call.cpu + 0#64) = aeadAadCount s at h
    simpa only [BitVec.add_zero, lengthA] using h
  have wordHi : work.mem.read64 (lengthBlockAddr call.cpu + 8#64) = BitVec.ofNat 64 ciphertext.size := by
    rw [show work.mem.read64 (lengthBlockAddr call.cpu + 8#64) =
       (aeadLengthsMemory s).read64 (lengthBlockAddr call.cpu + 8#64) from blockWord 1 (by decide), written]
    exact (writeWords_word s.mem (lengthBlockAddr call.cpu) words 2 1 (by decide) (by decide)).trans lengthC
  have lengthData := aead_length_block_bytes work.mem (lengthBlockAddr call.cpu) call.aad.bytes ciphertext
    call.aad_count_fits limit wordLo wordHi
  have regs (i : Fin 7) := (checked_helper_reg returned i).trans (mac_args_keeps _ s i (.inr (.inr (.inl rfl))))
  have stable (p : Word) (away : 368 ≤ (p - (aeadStack call.cpu).base).toNat) : out.mem.cells p = s.mem.cells p := by
    have allowed := absorb_outside call p away
    rw [keep p allowed.1 allowed.2, afterControl p (by omega), written]
    apply writeWords_outside
    rw [length_block_address, copy_offset_distance _ _ 336 (by omega)]
    omega
  refine ⟨out, setup ++ pass, by simpa only [List.append_assoc] using run, ?_,
    returned.returns.trans (lengths_resume mode base), ready.advance accepts (returned.sp.trans stack)
      returned.replay.final_running regs stable ?_, ?_⟩
  · rw [List.length_append, body.event_count]
    change 10 + pass.length ≤ _
    obtain ⟨inside, eq, replay⟩ := nested.body
    rw [eq, List.length_cons, replay.event_count, count]
    decide +kernel
  · change AeadAccumulator call.cpu (aeadKeyWords call.cpu block)
      (nativeAbsorb _ _ _ (messageChunks (messageAt work.mem (lengthBlockAddr call.cpu) 16)) true) out at post
    rw [lengthData] at post
    exact post

  · exact ⟨s, pass, by rw [body.decoded_events], pc, ready.stack, aadAddress, read, low, high, ctrlLow, ctrlHigh,
      nested.blocks_trace site (lengths_site mode).2.1 (stack.trans ready.stack)
        (a0.trans (congrArg (· + 64#64) ready.stack)) (a1.trans (congrArg (· + 128#64) ready.stack)) count
        ((id.gpr work 2#5 (by decide)).trans (a2.trans ready.stack))⟩

end Crypto.Poly1305.ARM64
