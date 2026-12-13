import Proofs.Poly1305.ARM64AeadAbsorb
import Proofs.ChaCha20.ARM64XorEntry

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (copy_offset_distance regionSlice regionSlice_valid regionSlice_inside regionSlice_subset disjoint_subsets EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.ARM64 (XorResources XorResult inputDisjoint memoryBuffer xorKeyRegion xorNonceRegion xorFrameRegion
  xorInputRegion xorOutputRegion xorPath runXor xorBufferState xorWholePath xorCounterAddress xorCountAddress
  xor_buffer_registers xor_buffer_input_abi xorOffset xorBodyOffset XorLinkedEntry xor_whole_bound wrapperFrame)

def aeadInputPayload (s : Arm64.State) (text : Crypto.Reference.ByteList) (n : Nat) : Region :=
  regionSlice (aeadTextRegion s text) text.offset n

def aeadOutputPayload (s : Arm64.State) (capacity n : Nat) : Region :=
  regionSlice (aeadOutputRegion s capacity) 24 n

theorem aead_accepted {mode : AeadMode} {text : ByteArray} {capacity : Nat}
    (ok : gatesRead mode text.size capacity = none) :
    mode.hasTag text ∧ mode.required text ≤ capacity := by
  have noShort : ¬(mode = .openPacket ∧ text.size < 16) := by
    intro short
    simp [gatesRead, if_pos short] at ok
  refine ⟨fun kind => Nat.le_of_not_lt fun h => noShort ⟨kind, h⟩, ?_⟩
  rw [gatesRead, if_neg noShort] at ok
  by_contra! small
  have count : (if mode = .seal then text.size else text.size - 16) = mode.ciphertextSize text := by
    cases mode <;> rfl
  rw [count, ← AeadMode.required, if_pos small] at ok
  contradiction

private theorem cipher_fit {base mode} (call : AeadInvocation base mode)
    (accepted : gatesRead mode call.text.bytes.size call.capacity = none) :
    24 + mode.ciphertextSize call.text.bytes ≤ call.capacity := by
  have cap := (aead_accepted accepted).2
  cases mode <;> simp [AeadMode.required, AeadMode.minimumCapacity, AeadMode.ciphertextSize] at cap ⊢ <;> omega

structure AeadCipherArgs (origin : Arm64.State) (text : Crypto.Reference.ByteList) (n : Nat) (s : Arm64.State) : Prop where
  sp : s.sp = aeadWorkspace origin
  key : s.readReg64 .x0 = (aeadKey origin).base
  nonce : s.readReg64 .x1 = (aeadNonce origin).base
  counter : s.readReg64 .x2 = 1#64
  input : s.readReg64 .x3 = (aeadInputPayload origin text n).base
  output : s.readReg64 .x4 = (aeadOutputPayload origin 0 n).base
  count : (s.readReg64 .x5).toNat = n
  live : s.status = .Running

theorem AeadCipherArgs.enter {origin text n s} (args : AeadCipherArgs origin text n s) (id : CallId) :
    AeadCipherArgs origin text n (id.enter s) := by
  refine ⟨(id.stack s).trans args.sp, (id.statePointer s).trans args.key, (id.secondArgument s).trans args.nonce,
    (id.gpr s 2#5 (by decide)).trans args.counter, (id.gpr s 3#5 (by decide)).trans args.input,
    (id.gpr s 4#5 (by decide)).trans args.output, ?_, ?_⟩
  · exact (congrArg BitVec.toNat (id.gpr s 5#5 (by decide))).trans args.count
  · rw [CallId.enter, call_state]
    exact args.live

structure AeadBufferArgs (origin : Arm64.State) (text : Crypto.Reference.ByteList) (n : Nat)
    (s : Arm64.State) : Prop where
  sp : s.sp = aeadWorkspace origin
  key : s.readReg64 .x0 = (aeadKey origin).base
  nonce : s.readReg64 .x1 = (aeadNonce origin).base
  counter : xorCounterAddress s = s.sp + 128#64
  input : s.readReg64 .x3 = (aeadInputPayload origin text n).base
  count : xorCountAddress s = s.sp + 136#64
  output : s.readReg64 .x5 = (aeadOutputPayload origin 0 n).base
  counterWord : s.mem.read32 (xorCounterAddress s) = 1#32
  countWord : (s.mem.read64 (xorCountAddress s)).toNat = n
  live : s.status = .Running

theorem AeadBufferArgs.enter {origin text n s} (args : AeadBufferArgs origin text n s) (id : CallId) :
    AeadBufferArgs origin text n (id.enter s) := by
  have c : xorCounterAddress (id.enter s) = xorCounterAddress s := id.gpr s 2#5 (by decide)
  have n : xorCountAddress (id.enter s) = xorCountAddress s := id.gpr s 4#5 (by decide)
  refine ⟨(id.stack s).trans args.sp, (id.statePointer s).trans args.key, (id.secondArgument s).trans args.nonce,
    c.trans (args.counter.trans (congrArg (· + 128#64) (id.stack s).symm)),
    (id.gpr s 3#5 (by decide)).trans args.input,
    n.trans (args.count.trans (congrArg (· + 136#64) (id.stack s).symm)),
    (id.gpr s 5#5 (by decide)).trans args.output, ?_, ?_, ?_⟩
  · rw [c, id.memory]; exact args.counterWord
  · rw [n, id.memory]; exact args.countWord
  · rw [CallId.enter, call_state]; exact args.live

theorem AeadBufferArgs.normalized {origin text n s} (args : AeadBufferArgs origin text n s) :
    AeadCipherArgs origin text n (xorBufferState s) := by
  obtain ⟨key, nonce, ctr, src, out, count, _⟩ := xor_buffer_registers s
  have counter : (xorBufferState s).readReg64 .x2 = 1#64 := by
    have h := ctr.trans args.counterWord
    change (s.mem.read32 (xorCounterAddress s)).setWidth 64 = _
    rw [args.counterWord]
    rfl
  exact ⟨args.sp, key.trans args.key, nonce.trans args.nonce, counter, src.trans args.input, out.trans args.output,
    (congrArg BitVec.toNat count).trans args.countWord, args.live⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem aead_cipher_resources {base mode s events} (call : AeadInvocation base mode)
    (prior : AeadReplay base call.cpu events s) (id : CallId)
    (accepted : gatesRead mode call.text.bytes.size call.capacity = none)
    (args : AeadBufferArgs call.cpu call.text (mode.ciphertextSize call.text.bytes) s) :
    XorResources (xorBufferState (id.enter s)) := by
  let n := mode.ciphertextSize call.text.bytes
  let called := xorBufferState (id.enter s)
  let source := aeadInputPayload call.cpu call.text n
  let target := aeadOutputPayload call.cpu call.capacity n
  let frame := regionSlice (aeadStack call.cpu) 0 208
  let payload := aeadBytesRegion (call.cpu.readReg64 .x2) call.text
  have prepared := (args.enter id).normalized
  have memory : called.mem = s.mem := id.memory s
  have key : xorKeyRegion called = aeadKey call.cpu := by unfold xorKeyRegion; rw [prepared.key]; rfl
  have nonce : xorNonceRegion called = aeadNonce call.cpu := by unfold xorNonceRegion; rw [prepared.nonce]; rfl
  have input : xorInputRegion called = source := by
    unfold xorInputRegion
    rw [prepared.input, prepared.count]
    rfl
  have output : xorOutputRegion called = target := by
    unfold xorOutputRegion
    rw [prepared.output, prepared.count]
    rfl
  have stack : xorFrameRegion called = frame := by
    unfold xorFrameRegion
    rw [prepared.sp, aead_workspace, BitVec.add_sub_cancel]
    simp only [frame, regionSlice, BitVec.add_zero]
  have nk : n ≤ call.text.bytes.size := by cases mode <;> simp [n, AeadMode.ciphertextSize]
  have extent := call.text_extent
  have inside : call.text.offset + n ≤ (aeadTextRegion call.cpu call.text).bytes := by
    obtain ⟨_, _, _, layout⟩ := call.textLayout
    change call.text.offset + n ≤ call.text.size
    omega
  have subPayload : ∀ p, source.Contains p → payload.Contains p :=
    regionSlice_subset _ _ _ _ _ extent (by rfl) (Nat.add_le_add_left nk _)
      (by change call.text.offset + call.text.bytes.size ≤ call.text.size
          obtain ⟨_, _, _, _⟩ := call.textLayout
          omega)
  have subText : ∀ p, source.Contains p → (aeadTextRegion call.cpu call.text).Contains p :=
    regionSlice_inside _ _ _ extent inside
  have subOutput : ∀ p, target.Contains p → (aeadOutputRegion call.cpu call.capacity).Contains p :=
    regionSlice_inside _ _ _ call.outputExtent (cipher_fit call accepted)
  have subStack : ∀ p, frame.Contains p → (aeadStack call.cpu).Contains p :=
    regionSlice_inside _ 0 208 call.stackExtent (by change 0 + 208 ≤ 464; decide)
  have fullStack := call.stackExtent
  refine ⟨prepared.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prepared.sp, aeadWorkspace]
    exact aead_frame_aligned _ call.stackAlign 256 (by decide)
  · rw [stack]
    exact regionSlice_valid _ 0 208 fullStack (by change 0 + 208 ≤ 464; decide)
  · have one : called.readReg32 .x2 = 1#32 := by
      change (called.readReg64 .x2).setWidth 32 = _
      rw [prepared.counter]
      rfl
    rw [input, one]
    exact cipher_chunks_count n call.counter
  · rw [key]
    exact call.extent _ (by simp [aeadInputRegions])
  · rw [nonce]
    exact call.extent _ (by simp [aeadInputRegions])
  · rw [input]
    exact regionSlice_valid _ _ _ extent inside
  · rw [output]
    exact regionSlice_valid _ _ _ call.outputExtent (cipher_fit call accepted)
  · rw [key, stack]
    exact fun p h => call.stackInputs _ (by simp [aeadInputRegions]) p ⟨subStack p h.2, h.1⟩
  · rw [nonce, stack]
    exact fun p h => call.stackInputs _ (by simp [aeadInputRegions]) p ⟨subStack p h.2, h.1⟩
  · rw [input, stack]
    exact fun p h => call.stackInputs _ (by simp [aeadInputRegions]) p ⟨subStack p h.2, subText p h.1⟩
  · rw [output, key]
    exact fun p h => call.outputInputs _ (by simp [aeadInputRegions]) p ⟨subOutput p h.1, h.2⟩
  · rw [output, nonce]
    exact fun p h => call.outputInputs _ (by simp [aeadInputRegions]) p ⟨subOutput p h.1, h.2⟩
  · rw [output, input]
    exact disjoint_subsets (call.outputInputs _ (by simp [aeadInputRegions])) subOutput subText
  · rw [output, stack]
    exact fun p h => call.stackOutput p ⟨subStack p h.2, subOutput p h.1⟩
  · rw [key, memory]
    exact fun p hp => prior.keeps_read p 1 (call.inputRead _ (by simp [aeadReadRegions]) p hp)
  · rw [nonce, memory]
    exact fun p hp => prior.keeps_read p 1 (call.inputRead _ (by simp [aeadReadRegions]) p hp)
  · rw [input, memory]
    exact fun p hp => prior.keeps_read p 1 (call.inputRead payload (by simp [payload, aeadReadRegions]) p (subPayload p hp))
  · rw [stack, memory]
    exact fun p hp => prior.keeps_read p 1 (call.stackRead p (subStack p hp))
  · rw [stack, memory]
    exact fun p hp => (prior.keeps_write p 1).trans (call.stackWrite p (subStack p hp))
  · rw [output, memory]
    exact fun p hp => (prior.keeps_write p 1).trans (call.outputWrite p (subOutput p hp))

theorem AeadInvocation.external_unchanged {base mode} (call : AeadInvocation base mode)
    {s : Arm64.State} (frame : ∀ p, 464 ≤ (p - (aeadStack call.cpu).base).toNat → s.mem.cells p = call.cpu.mem.cells p)
    (r : Region) (member : r ∈ aeadInputRegions call.cpu call.text call.aad) :
    ∀ p, r.Contains p → s.mem.cells p = call.cpu.mem.cells p :=
  fun p hp => frame p (caller_outside_delta _ call.stackExtent p (fun hs => call.stackInputs _ member p ⟨hs, hp⟩))

theorem AeadInvocation.text_unchanged {base mode} (call : AeadInvocation base mode)
    {s : Arm64.State} (frame : ∀ p, 464 ≤ (p - (aeadStack call.cpu).base).toNat → s.mem.cells p = call.cpu.mem.cells p) :
    EncodedByteList s.mem (call.cpu.readReg64 .x2) call.text :=
  call.textEncoding.preserved call.textLayout (Nat.le_refl _) call.text_extent
    (call.external_unchanged frame (aeadTextRegion call.cpu call.text) (by simp [aeadInputRegions]))

theorem input_slice_bytes {base mode} {s : Arm64.State} (call : AeadInvocation base mode)
    (frame : ∀ p, 464 ≤ (p - (aeadStack call.cpu).base).toNat → s.mem.cells p = call.cpu.mem.cells p) :
    let n := mode.ciphertextSize call.text.bytes
    memoryBuffer s.mem (aeadInputPayload call.cpu call.text n).base n = call.text.bytes.extract 0 n := by
  dsimp only
  let n := mode.ciphertextSize call.text.bytes
  have bound : n ≤ call.text.bytes.size := by cases mode <;> simp [n, AeadMode.ciphertextSize]
  have value := call.text_unchanged frame
  have message : messageAt s.mem (aeadBytesRegion (call.cpu.readReg64 .x2) call.text).base call.text.bytes.size =
      call.text.bytes := by
    apply ByteArray.ext
    apply Array.ext
    · exact messageAt_size _ _ _
    · intro i hi hj
      change (messageAt s.mem (aeadBytesRegion (call.cpu.readReg64 .x2) call.text).base call.text.bytes.size)[i]'hi =
        call.text.bytes[i]'hj
      rw [messageAt_get]
      change UInt8.ofBitVec (s.mem.read8
        (call.cpu.readReg64 .x2 + BitVec.ofNat 64 call.text.offset + BitVec.ofNat 64 i)) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, value.bytes ⟨i, hj⟩, getElem!_pos call.text.bytes i hj]
  change memoryBuffer _ _ n = call.text.bytes.extract 0 n
  have slice : (messageAt s.mem (aeadBytesRegion (call.cpu.readReg64 .x2) call.text).base call.text.bytes.size).extract 0 n =
      call.text.bytes.extract 0 n := congrArg (fun bytes : ByteArray => bytes.extract 0 n) message
  rw [← slice, messageAt_extract, Nat.min_eq_left bound, Nat.sub_zero, BitVec.add_zero]
  rfl

private theorem input_key_bytes {base mode} {s : Arm64.State} (call : AeadInvocation base mode)
    (frame : ∀ p, 464 ≤ (p - (aeadStack call.cpu).base).toNat → s.mem.cells p = call.cpu.mem.cells p) :
    readBytes s.mem (aeadKey call.cpu).base 32 = call.key ∧ readBytes s.mem (aeadNonce call.cpu).base 12 = call.nonce := by
  constructor
  · rw [← call.keyEncoding]
    apply Vector.ext
    intro i hi
    have member : aeadKey call.cpu ∈ aeadInputRegions call.cpu call.text call.aad := by simp [aeadInputRegions]
    have kept := call.external_unchanged frame _ member _ (caller_region_contains_offset _ (call.extent _ member) i hi)
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, kept]
  · rw [← call.nonceEncoding]
    apply Vector.ext
    intro i hi
    have member : aeadNonce call.cpu ∈ aeadInputRegions call.cpu call.text call.aad := by simp [aeadInputRegions]
    have kept := call.external_unchanged frame _ member _ (caller_region_contains_offset _ (call.extent _ member) i hi)
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, kept]

structure AeadCipherResult (origin : Arm64.State) (mode : AeadMode) (text : ByteArray)
    (key : EthLib.Cryptography.ChaCha20Poly1305.Key) (nonce : EthLib.Cryptography.ChaCha20Poly1305.Nonce)
    (s out : Arm64.State) : Prop where
  reference :
    let n := mode.ciphertextSize text
    Crypto.Reference.chacha20Xor key 1 nonce (text.extract 0 n) =
      .ok (memoryBuffer out.mem (aeadOutputPayload origin 0 n).base n)
  frame : ∀ p, 208 ≤ (p - (aeadStack origin).base).toNat →
    mode.ciphertextSize text ≤ (p - (aeadOutputPayload origin 0 0).base).toNat →
    out.mem.cells p = s.mem.cells p
  stack : out.sp = aeadWorkspace origin
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) ∨ i.val = 1

structure AeadXorTrace {base mode} (call : AeadInvocation base mode) (id : CallId)
    (events : List InstructionObservation) : Prop where
  trace : ∃ entered, let start := LinkedRoutine.chaCha20.address base
    events = callEvent base id (aeadWorkspace call.cpu) :: events.tail ∧
    entered.pc = start + BitVec.ofNat 64 Crypto.ChaCha20.ARM64.xorOffset ∧
    entered.readReg64 .lr = id.resume base ∧
    AeadBufferArgs call.cpu call.text (mode.ciphertextSize call.text.bytes) entered ∧
    XorLinkedEntry entered ∧
    (Crypto.ChaCha20.ARM64.program start).CodeLoaded entered.mem ∧
    Crypto.ChaCha20.ARM64.Replay start entered (xorWholePath entered) events.tail
      (runXor (xorBufferState entered))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7800000 in
theorem aead_xor {base mode s first} (call : AeadInvocation base mode)
    (prior : AeadReplay base call.cpu first s) (id : CallId) (site : CallReady base id s)
    (kind : id.site.callee = .chaCha20Xor)
    (accepted : gatesRead mode call.text.bytes.size call.capacity = none)
    (args : AeadBufferArgs call.cpu call.text (mode.ciphertextSize call.text.bytes) s)
    (frame : ∀ p, 464 ≤ (p - (aeadStack call.cpu).base).toNat → s.mem.cells p = call.cpu.mem.cells p) :
    ∃ out events, AeadReplay base call.cpu (first ++ events) out ∧ out.pc = id.resume base ∧
      AeadCipherResult call.cpu mode call.text.bytes call.key call.nonce s out ∧
      events.length ≤ 29 + 1515 * ((mode.ciphertextSize call.text.bytes + 63) / 64) ∧
      AeadXorTrace call id events := by
  let called := id.enter s
  let entered := xorBufferState called
  have raw := args.enter id
  have expanded := raw.normalized
  have resources := aead_cipher_resources call prior id accepted args
  obtain ⟨keyAway, nonceAway, sourceAway⟩ := resources.inputs_away
  have image := prior.keeps_code _ (call.code .chaCha20 (by simp [aeadRoutines]))
  have counterGrant : called.mem.canRead (xorCounterAddress called) 4 = true := by
    rw [raw.counter, raw.sp, id.memory, aead_workspace, BitVec.add_assoc]
    exact prior.keeps_read _ _ (call.stack_canRead 336 4 (by decide))
  have countGrant : called.mem.canRead (xorCountAddress called) 8 = true := by
    rw [raw.count, raw.sp, id.memory, aead_workspace, BitVec.add_assoc]
    exact prior.keeps_read _ _ (call.stack_canRead 344 8 (by decide))
  have distance (off j : Word) : called.sp + off + j - (called.sp - 96#64) = (off + 96#64) + j := by
    rw [BitVec.sub_eq_add_neg called.sp, ← BitVec.sub_sub, BitVec.add_assoc, BitVec.add_comm called.sp,
      BitVec.add_sub_cancel, BitVec.sub_neg, BitVec.add_assoc, BitVec.add_comm j, ← BitVec.add_assoc]
  have counterAway : inputDisjoint called (xorCounterAddress called) 4 := by
    intro j hj
    unfold Crypto.ChaCha20.atByte
    rw [raw.counter, wrapperFrame, distance]
    change 96 ≤ (BitVec.ofNat 64 224 + BitVec.ofNat 64 j).toNat
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  have countAway : inputDisjoint called (xorCountAddress called) 8 := by
    intro j hj
    unfold Crypto.ChaCha20.atByte
    rw [raw.count, wrapperFrame, distance]
    change 96 ≤ (BitVec.ofNat 64 232 + BitVec.ofNat 64 j).toNat
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  let entry : XorLinkedEntry called := ⟨resources.entry, counterGrant, countGrant, counterAway, countAway⟩
  obtain ⟨events, replay, work, result, facts, returned, sp, observed⟩ :=
    cipher_call id s site kind image entry keyAway nonceAway sourceAway
  have mem : entered.mem = s.mem := id.memory s
  have cipher := result.reference
  change Crypto.Reference.chacha20Xor _ _ _ _ = _ at cipher
  have count : (entered.readReg32 .x2) = 1#32 := by
    change ((entered.readReg64 .x2).setWidth 32) = _
    rw [expanded.counter]
    rfl
  obtain ⟨k, n⟩ := input_key_bytes call frame
  rw [count, expanded.key, expanded.nonce, expanded.input, expanded.output, expanded.count,
    mem, k, n, input_slice_bytes call frame] at cipher
  refine ⟨runXor entered, events, prior.append replay, returned, ⟨cipher, ?_, sp.trans args.sp, facts.status, ?_⟩, ?_, ?_⟩
  · intro p away written
    have base : entered.sp - 208#64 = (aeadStack call.cpu).base := by
      rw [expanded.sp, aead_workspace, BitVec.add_sub_cancel]
    have exterior := result.frame p (by rwa [base]) (by
      rw [expanded.count, expanded.output]
      exact written)
    simpa only [mem] using exterior
  · intro i
    by_cases link : i.val = 1
    · exact Or.inr link
    · apply Or.inl
      rw [facts.saved]
      have z : i.val ≠ 0 → BitVec.ofNat 5 (17 + i.val) ≠ 30#5 := by
        intro _ equal
        have bits := congrArg BitVec.toNat equal
        have bound := i.isLt
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 17 + i.val < 2 ^ 5)] at bits
        omega
      unfold Crypto.HMACSHA256.ARM64.savedRegister
      split
      · exact id.gpr s 29#5 (by decide)
      · rename_i neZero
        let index : Fin 31 := ⟨17 + i.val, by have := i.isLt; omega⟩
        have lo : 18 ≤ index.val := by dsimp [index]; omega
        exact ((xor_buffer_input_abi called).x18_to_x30 index lo).trans (id.gpr s _ (z neZero))
  · have bound := work.event_count.trans_le (xor_whole_bound called)
    have size := congrArg BitVec.toNat (Crypto.ChaCha20.ARM64.setup_values entered).2.2.2.2.2.2
    change Crypto.ChaCha20.ARM64.remainingBytes (Crypto.ChaCha20.ARM64.streamSetup entered) = _ at size
    rw [size, expanded.count] at bound
    have total : events.length = 1 + events.tail.length := by
      conv_lhs => rw [observed]
      simp [Nat.add_comm]
    rw [total]
    omega

  · have fetched := id.fetched s site.pc site.source site.live
    have start : called.pc = LinkedRoutine.chaCha20.address base + BitVec.ofNat 64 Crypto.ChaCha20.ARM64.xorOffset := by
      calc
        called.pc = id.site.callee.address base := fetched.2.1
        _ = LinkedRoutine.chaCha20Xor.address base := congrArg (fun r : LinkedRoutine => r.address base) kind
        _ = _ := xor_address base
    exact ⟨called, by conv_lhs => rw [observed, args.sp], start, fetched.2.2.1, raw,
      entry, by rw [id.memory]; exact image, work⟩

end Crypto.Poly1305.ARM64
