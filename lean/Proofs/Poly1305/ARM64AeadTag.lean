import Proofs.Poly1305.ARM64AeadMacData

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (Tag poly1305 poly1305Key macData clampR)

def emitCall : AeadMode → CallId
  | .seal => .sealEmit
  | .openPacket => .openEmit

def aeadTagAddr (s : Arm64.State) : Word := aeadWorkspace s + 144#64

theorem aead_tag_address (s : Arm64.State) :
    aeadTagAddr s = (aeadStack s).base + 352#64 := by
  rw [aeadTagAddr, aead_workspace, BitVec.add_assoc]
  rfl

def tagResumeOffset : AeadMode → Nat
  | .seal => 0x120
  | .openPacket => 0x104

theorem emit_checked (mode : AeadMode) :
    checkStraightLine (routineImage (aeadRoutine mode).bytes) (aeadEmitOffset mode) aeadEmitArgs = true := by
  cases mode
  · exact aead_fragments_checked.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact aead_fragments_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem emit_site (mode : AeadMode) :
    (emitCall mode).site.caller = aeadRoutine mode ∧ (emitCall mode).site.callee = .emit ∧
    BitVec.ofNat 64 (aeadEmitOffset mode) + 8#64 = BitVec.ofNat 64 (emitCall mode).site.offset := by
  cases mode <;> exact ⟨rfl, rfl, rfl⟩

theorem emit_resume (mode : AeadMode) (base : Word) :
    (emitCall mode).resume base = (aeadRoutine mode).address base + BitVec.ofNat 64 (tagResumeOffset mode) := by
  cases mode <;> rfl

def expectedTag {base mode} (call : AeadInvocation base mode) (ciphertext : ByteArray) : Tag :=
  poly1305 (poly1305Key call.key call.nonce) (macData call.aad.bytes ciphertext)

abbrev authenticatedValue {base mode} (call : AeadInvocation base mode) (block : Arm64.Memory) (ciphertext : ByteArray) :=
  let key := aeadKeyWords call.cpu block
  aeadAccumulator (initWord key 3).toNat (initWord key 4).toNat call.aad.bytes ciphertext

structure AeadTagState {base mode} (call : AeadInvocation base mode) (block : Arm64.Memory)
    (ciphertext : ByteArray) (out : Arm64.State) : Prop where
  pc : out.pc = (aeadRoutine mode).address base + BitVec.ofNat 64 (tagResumeOffset mode)
  state : AeadAuthenticated base mode call block ciphertext (authenticatedValue call block ciphertext) out
  tag : readBytes out.mem (aeadTagAddr call.cpu) 16 = expectedTag call ciphertext

structure AeadEmitTrace {base mode} (call : AeadInvocation base mode) (events : List InstructionObservation) : Prop where
  trace : ∃ tail,
    events = stepEvents ((aeadRoutine mode).address base + BitVec.ofNat 64 (aeadEmitOffset mode))
      (aeadWorkspace call.cpu) [[], []] ++ tail ∧
    HelperTrace base (emitCall mode) ⟨aeadWorkspace call.cpu, aeadStatePtr call.cpu, aeadTagAddr call.cpu, 0, 0⟩ tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11000000 in
theorem aead_emit_tag {base mode block ciphertext s first} (call : AeadInvocation base mode)
    (prior : AeadReplay base call.cpu first s)
    (ready : AeadAuthenticated base mode call block ciphertext (authenticatedValue call block ciphertext) s)
    (pc : s.pc = (aeadRoutine mode).address base + BitVec.ofNat 64 (aeadEmitOffset mode))
    (accepts : gatesRead mode call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay base call.cpu (first ++ events) out ∧ events.length = 17 ∧
      AeadTagState call block ciphertext out ∧ AeadEmitTrace call events := by
  let id := emitCall mode
  let program := aeadRoutine mode
  let work := runDecoded aeadEmitArgs s
  let inside := id.enter work
  obtain ⟨a0, a1, mem, sp, stepped, live⟩ := aead_emit_args_effect s
  have member : program ∈ aeadRoutines mode := by simp [program, aeadRoutines]
  obtain ⟨setup, prep, body⟩ := prior.fragment (r := program) (emit_checked mode) pc
    (call.code program member) (live.trans ready.live)
  have atCall : work.pc = id.site.caller.address base + BitVec.ofNat 64 id.site.offset := by
    rw [stepped, pc, BitVec.add_assoc, (emit_site mode).2.2, (emit_site mode).1]
  have site := prep.callReady call id atCall (live.trans ready.live) (by rw [(emit_site mode).1]; exact member)
    (by change (emitCall mode).site.callee ∈ aeadRoutines mode; simp [(emit_site mode).2.1, aeadRoutines])
  have p0 : work.readReg64 .x0 = aeadStatePtr call.cpu := a0.trans (congrArg (· + 64#64) ready.stack)
  have p1 : work.readReg64 .x1 = aeadTagAddr call.cpu := a1.trans (congrArg (· + 144#64) ready.stack)
  have read (i : Nat) (hi : i + 8 ≤ 64) :
      inside.mem.canRead (inside.readReg64 .x0 + BitVec.ofNat 64 i) 8 = true := by
    rw [id.memory, id.statePointer, p0, aead_state_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact prep.keeps_read _ _ (call.stack_canRead (272 + i) 8 (by omega))
  have write (i : Nat) (hi : i + 8 ≤ 16) :
      inside.mem.canWrite (inside.readReg64 .x1 + BitVec.ofNat 64 i) 8 = true := by
    rw [id.memory, id.secondArgument, p1, aead_tag_address, BitVec.add_assoc, ← BitVec.ofNat_add, prep.keeps_write]
    exact call.stack_canWrite (352 + i) 8 (by omega)
  have grants : EmitMemory inside := ⟨by simpa using read 0 (by decide), read 8 (by decide), read 16 (by decide),
    read 48 (by decide), read 56 (by decide), by simpa using write 0 (by decide), write 8 (by decide)⟩
  have bound : stateAccumulator work.mem (work.readReg64 .x0) < 2 * modulus := by
    rw [mem, p0, ready.accumulator.exactValue]
    exact ready.accumulator.reduced.trans_le (by decide)
  obtain ⟨out, events, returned, cost, tag, exterior, nested⟩ :=
    emit_call id work site (emit_site mode).2.1 grants bound
  have regs (i : Fin 7) := (checked_helper_reg returned i).trans (mac_args_keeps _ s i (.inr (.inr (.inr rfl))))
  have same (p : Word) (away : 16 ≤ (p - aeadTagAddr call.cpu).toNat) : out.mem.cells p = s.mem.cells p := by
    rw [exterior p (by rwa [p1]), mem]
  have frame (p : Word) (away : 368 ≤ (p - (aeadStack call.cpu).base).toNat) :
      out.mem.cells p = s.mem.cells p := by
    apply same
    rw [aead_tag_address, copy_offset_distance _ _ 352 (by omega)]
    omega
  have stateSame (i : Nat) (hi : i < 8) :
      out.mem.read64 (aeadStatePtr call.cpu + BitVec.ofNat 64 (8 * i)) =
      s.mem.read64 (aeadStatePtr call.cpu + BitVec.ofNat 64 (8 * i)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply same
    rw [aeadStatePtr, aeadTagAddr, BitVec.add_assoc, bv_add_sub_add_left]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have h := j.isLt
    omega
  have state : AeadAccumulator call.cpu (aeadKeyWords call.cpu block) (authenticatedValue call block ciphertext) out := by
    refine ⟨fun i lo hi => (stateSame i hi).trans (ready.accumulator.initialKey i lo hi), ?_, ready.accumulator.reduced⟩
    have zero := stateSame 0 (by decide)
    change out.mem.read64 (aeadStatePtr call.cpu + 0#64) = s.mem.read64 (aeadStatePtr call.cpu + 0#64) at zero
    rw [BitVec.add_zero] at zero
    rw [stateAccumulator, zero, show out.mem.read64 (aeadStatePtr call.cpu + 8#64) = _ from stateSame 1 (by decide),
      show out.mem.read64 (aeadStatePtr call.cpu + 16#64) = _ from stateSame 2 (by decide)]
    exact ready.accumulator.exactValue
  have r : (initWord (aeadKeyWords call.cpu block) 3).toNat + radix * (initWord (aeadKeyWords call.cpu block) 4).toNat =
      clampR (poly1305Key call.key call.nonce) := by
    have eq := readKeyWords_clamp block (aeadWorkspace call.cpu)
    rw [ready.key] at eq
    exact eq
  have add : stateAddend s.mem (aeadStatePtr call.cpu) = keyAddend (poly1305Key call.key call.nonce) := by
    have lo : s.mem.read64 (aeadStatePtr call.cpu + 48#64) = initWord (aeadKeyWords call.cpu block) 6 :=
      ready.accumulator.initialKey 6 (by decide) (by decide)
    have hi : s.mem.read64 (aeadStatePtr call.cpu + 56#64) = initWord (aeadKeyWords call.cpu block) 7 :=
      ready.accumulator.initialKey 7 (by decide) (by decide)
    rw [stateAddend, lo, hi]
    have eq := readKeyWords_addend block (aeadWorkspace call.cpu)
    rw [ready.key] at eq
    exact eq
  rw [p0, p1, mem, ready.accumulator.exactValue] at tag
  have proof := tag.trans (aead_tag call.key call.nonce call.aad.bytes ciphertext _ _ _ r (clampHigh_divisible _) add)
  refine ⟨out, setup ++ events, ?_, ?_, ⟨returned.returns.trans (emit_resume mode base),
    ready.advance accepts (returned.sp.trans sp) returned.replay.final_running regs frame state, proof⟩, ?_⟩
  · simpa only [List.append_assoc] using prep.append (.poly returned.replay)
  · rw [List.length_append, body.event_count, cost]
    decide +kernel

  · exact ⟨events, by rw [body.decoded_events, emit_arg_events, pc, ready.stack],
      nested.emit_trace site (emit_site mode).2.1 (sp.trans ready.stack) p0 p1⟩

end Crypto.Poly1305.ARM64
