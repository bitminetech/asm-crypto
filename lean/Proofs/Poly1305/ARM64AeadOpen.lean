import Proofs.Poly1305.ARM64AeadVerify
import Proofs.Poly1305.ARM64AeadReturn

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (stack_mask)
open Crypto.ChaCha20.ARM64 (memoryBuffer xorCounterAddress xorCountAddress)
open Crypto.Reference (sealedCiphertext sealedTag)
open EthLib.Cryptography.ChaCha20Poly1305 (crypt_size)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem rejected_tag {base block ciphertext s} (call : AeadInvocation base .openPacket)
    (facts : OpenTagChecked call block ciphertext s)
    (accepts : gatesRead .openPacket call.text.bytes.size call.capacity = none)
    (mismatch : expectedTag call ciphertext ≠ sealedTag call.text.bytes) :
    AeadExitReady call s := by
  have plaintext := facts.state.openReference rfl
  change ciphertext = sealedCiphertext call.text.bytes at plaintext
  have bounds := AeadMode.valid_lengths .openPacket call.aad.bytes call.text.bytes call.aad_count_fits call.counter
  change EthLib.Cryptography.ChaCha20Poly1305.checkLengths call.aad.bytes.size
    (cipherLength call) = .ok () at bounds
  have packetSize : (sealedCiphertext call.text.bytes).size = cipherLength call := by
    rw [← plaintext]
    exact facts.state.size
  rw [← packetSize] at bounds
  have ref : aeadReference call = .authenticationFailed :=
    Crypto.Reference.chacha20_open_bad_tag _ _ _ _ _ ((aead_accepted accepts).1 rfl)
      (aead_accepted accepts).2 bounds (by rwa [plaintext] at mismatch)
  refine ⟨?_, facts.state.stack, facts.state.live, ?_, ?_, ?_, aead_saved_word call facts.state.saved⟩
  · have pc := facts.pc
    rw [if_neg mismatch] at pc
    exact pc
  · rw [ref, facts.status]
    rfl
  · intro value h
    rw [ref] at h
    change (none : Option Crypto.Reference.ByteList) = some value at h
    cases h
  · intro p away _
    exact facts.state.frame p away (fun h => by cases h)

private theorem open_entry_code : checkStraightLine openImage 0x12c openCipherArgs = true :=
  aead_fragments_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem open_exit_code : checkStraightLine openImage 0x154 openOutput = true :=
  aead_fragments_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

structure OpenOutputTrace {base} (call : AeadInvocation base .openPacket) (events : List InstructionObservation) : Prop where
  trace : ∃ cipher s,
    events = stepEvents (LinkedRoutine.openPacket.address base + 0x12c#64) (aeadWorkspace call.cpu)
      [[], [], [], [⟨true, aeadWorkspace call.cpu + 128#64, 4⟩], [], [],
        traceWrites (aeadWorkspace call.cpu) [136#64], [], []] ++ cipher ++ Crypto.HMACSHA256.ARM64.decodedEvents openOutput s ∧
    AeadXorTrace call .openCipher cipher ∧ s.pc = LinkedRoutine.openPacket.address base + 0x154#64 ∧
    s.sp = aeadWorkspace call.cpu ∧ s.readReg64 .x23 = call.cpu.readReg64 .x4 ∧
    s.mem.canWrite (s.readReg64 .x23 + 8#64) 8 = true ∧ s.mem.canWrite (s.readReg64 .x23 + 16#64) 8 = true

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11500000 in
theorem aead_finish_open {base block ciphertext s first} (call : AeadInvocation base .openPacket)
    (prior : AeadReplay base call.cpu first s) (ready : OpenTagChecked call block ciphertext s)
    (accepts : gatesRead .openPacket call.text.bytes.size call.capacity = none)
    (sameTag : expectedTag call ciphertext = sealedTag call.text.bytes) :
    ∃ out events, AeadReplay base call.cpu (first ++ events) out ∧
      events.length ≤ 42 + 1515 * ((cipherLength call + 63) / 64) ∧ AeadExitReady call out ∧ OpenOutputTrace call events := by
  let n := cipherLength call
  let p := call.cpu.readReg64 .x4
  let id := CallId.openCipher
  let prepared := runDecoded openCipherArgs s
  have k : s.readReg64 .x19 = (aeadKey call.cpu).base := ready.state.regs ⟨0, by decide⟩
  have nonce : s.readReg64 .x20 = (aeadNonce call.cpu).base := ready.state.regs ⟨1, by decide⟩
  have output : s.readReg64 .x23 = p := ready.state.regs ⟨4, by decide⟩
  have pc : s.pc = LinkedRoutine.openPacket.address base + 0x12c#64 := by
    have eq := ready.pc
    rwa [if_pos sameTag] at eq
  have align : s.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [ready.state.stack, aeadWorkspace, stack_mask _ (aead_frame_aligned _ call.stackAlign 256 (by decide))]
    rfl
  have counter : s.mem.canWrite (s.sp + 128#64) 4 = true := by
    rw [ready.state.stack, aead_workspace, BitVec.add_assoc]
    exact (prior.keeps_write _ _).trans (call.stack_canWrite 336 4 (by decide))
  have countGrant : s.mem.canWrite (s.sp + 136#64) 8 = true := by
    rw [ready.state.stack, aead_workspace, BitVec.add_assoc]
    exact (prior.keeps_write _ _).trans (call.stack_canWrite 344 8 (by decide))
  obtain ⟨a0, a1, a2, a3, a4, a5, memory, sp, moved, live⟩ := open_cipher_args_effect s align counter countGrant
  have args : AeadBufferArgs call.cpu call.text n prepared := by
    refine ⟨sp.trans ready.state.stack, a0.trans k, a1.trans nonce, ?_, a3.trans ready.state.pointer, ?_,
      a5.trans (congrArg (· + 24#64) output), ?_, ?_, live.trans ready.state.live⟩
    · rw [xorCounterAddress, a2, sp]
    · rw [xorCountAddress, a4, sp]
    · rw [xorCounterAddress, a2, memory, xorArgsMemory_counter]
    · rw [xorCountAddress, a4, memory, xorArgsMemory_count]
      exact ready.state.count
  have member : LinkedRoutine.openPacket ∈ aeadRoutines .openPacket := by simp [aeadRoutines, aeadRoutine]
  obtain ⟨setup, prep, setupReplay⟩ := prior.fragment (r := .openPacket) open_entry_code pc
    (call.code .openPacket member) args.live
  have atCall : prepared.pc = id.site.caller.address base + BitVec.ofNat 64 id.site.offset := by
    rw [moved, pc, BitVec.add_assoc]
    rfl
  have site := prep.callReady call id atCall args.live member (by simp [id, CallId.site, aeadRoutines])
  have marshal_frame (a : Word) (out : 368 ≤ (a - (aeadStack call.cpu).base).toNat) :
      prepared.mem.cells a = s.mem.cells a := by
    rw [memory]
    apply xorArgsMemory_frame
    apply Or.inr
    rw [ready.state.stack, aead_workspace, copy_offset_distance _ _ 208 (by omega)]
    omega
  have frame (a : Word) (out : 464 ≤ (a - (aeadStack call.cpu).base).toNat) :
      prepared.mem.cells a = call.cpu.mem.cells a := by
    rw [marshal_frame a (by omega)]
    exact ready.state.frame a out (fun h => by cases h)
  obtain ⟨decrypted, work, cipherRun, returned, effects, cost, xorTrace⟩ :=
    aead_xor call prep id site rfl accepts args frame
  let bytes := memoryBuffer decrypted.mem (p + 24#64) n
  have clear : Crypto.Reference.chacha20Xor call.key 1 call.nonce (sealedCiphertext call.text.bytes) = .ok bytes :=
    effects.reference
  have plainLength : bytes.size = n := messageAt_size _ _ _
  have capacity : 24 + n ≤ call.capacity := (aead_accepted accepts).2
  have capacityFits := call.capacityFits
  have keepsRegs (i : Fin 7) :
      (runDecoded openCipherArgs s).readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
        s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
    have check : ∀ j : Fin 7, openCipherArgs.all (fun ins =>
        (Crypto.Keccak256.ARM64.destinations ins).all fun r => decide (r ≠ .gpr (BitVec.ofNat 5 (19 + j.val)))) = true := by decide +kernel
    apply preserves_arguments
    · decide +kernel
    · intro op hit wrote
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (check i) op hit) _ wrote) rfl
  have stableOutput : decrypted.readReg64 .x23 = p :=
    (effects.gpr ⟨4, by decide⟩).trans ((keepsRegs ⟨4, by decide⟩).trans output)
  have stableCount : decrypted.readReg64 .x24 = BitVec.ofNat 64 bytes.size := by
    apply BitVec.eq_of_toNat_eq
    have count := (effects.gpr ⟨5, by decide⟩).trans (keepsRegs ⟨5, by decide⟩)
    change decrypted.readReg64 .x24 = s.readReg64 .x24 at count
    rw [count, ready.state.count, BitVec.toNat_ofNat, plainLength, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  have offset : decrypted.mem.canWrite (decrypted.readReg64 .x23 + 8#64) 8 = true := by
    rw [stableOutput]
    exact aead_output_canWrite call cipherRun 8 8 (by omega)
  have count : decrypted.mem.canWrite (decrypted.readReg64 .x23 + 16#64) 8 = true := by
    rw [stableOutput]
    exact aead_output_canWrite call cipherRun 16 8 (by omega)
  obtain ⟨mem, zero, stack, next, running⟩ := open_output_effect decrypted offset count
  let out := runDecoded openOutput decrypted
  have exitPC : decrypted.pc = LinkedRoutine.openPacket.address base + 0x154#64 := returned
  obtain ⟨suffix, run, last⟩ := cipherRun.fragment (r := .openPacket) open_exit_code exitPC
    (call.code _ member) (running.trans effects.live)
  have actual : out.mem = aeadOutputHeader decrypted.mem p (BitVec.ofNat 64 bytes.size) := by
    rw [mem, stableOutput, stableCount]
  have outputFrame (a : Word) (away : 368 ≤ (a - (aeadStack call.cpu).base).toNat)
      (h : 24 + n ≤ (a - p).toNat) : out.mem.cells a = s.mem.cells a := by
    have outside : n ≤ (a - (p + 24#64)).toNat := by
      rw [copy_offset_distance _ _ 24 (by omega)]
      omega
    have headerAway : 16 ≤ (a - (p + 8#64)).toNat := by
      rw [copy_offset_distance _ _ 8 (by omega)]
      omega
    rw [actual, header_frame _ _ _ _ headerAway, effects.frame a (by omega) outside]
    exact marshal_frame a away
  have size : decrypted.mem.read64 p = BitVec.ofNat 64 call.capacity := by
    apply frame_header_capacity call
    intro i hi
    let a := p + BitVec.ofNat 64 i
    have offset : n ≤ (a - (p + 24#64)).toNat := by
      change n ≤ (p + BitVec.ofNat 64 i - (p + 24#64)).toNat
      rw [bv_add_sub_add_left]
      change n ≤ (2 ^ 64 - 24 + i % 2 ^ 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      omega
    have side := capacity_untouched call i (by omega)
    exact (effects.frame a (Nat.le_trans (by decide : 208 ≤ 464) side) offset).trans (frame a side)
  have wellformed : (⟨call.capacity, 24, bytes⟩ : Crypto.Reference.ByteList).WellFormed := output_layout _ _ (by omega)
  have encoded : EncodedByteList out.mem p ⟨call.capacity, 24, bytes⟩ := by
    rw [actual]
    apply encoded_output_header _ _ _ _ size (by omega)
    rw [plainLength]
    rfl
  have ref : aeadReference call = .ok ⟨call.capacity, 24, bytes⟩ := by
    have shape := ready.state.openReference rfl
    change ciphertext = sealedCiphertext call.text.bytes at shape
    have count : (sealedCiphertext call.text.bytes).size = n := shape ▸ ready.state.size
    have lengths := AeadMode.valid_lengths .openPacket call.aad.bytes call.text.bytes call.aad_count_fits call.counter
    change EthLib.Cryptography.ChaCha20Poly1305.checkLengths call.aad.bytes.size n = .ok () at lengths
    rw [← count] at lengths
    apply open_from_calls _ _ _ _ _ ((aead_accepted accepts).1 rfl) capacity lengths
      (expectedTag call ciphertext) (by rw [shape]; rfl) sameTag bytes clear
  refine ⟨out, setup ++ work ++ suffix, by simpa only [List.append_assoc] using run, ?_,
    ⟨?_, stack.trans effects.stack, running.trans effects.live, by rw [ref, zero]; rfl, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.length_append, List.length_append, setupReplay.event_count, last.event_count]
    change 9 + work.length + 4 ≤ _
    change work.length ≤ 29 + 1515 * ((cipherLength call + 63) / 64) at cost
    omega
  · rw [next, exitPC, BitVec.add_assoc]
    rfl
  · intro value eq
    rw [ref] at eq
    injection eq with same
    subst value
    exact ⟨wellformed, encoded⟩
  · intro a away changed
    rw [ref] at changed
    change 24 + bytes.size ≤ (a - p).toNat at changed
    exact (outputFrame a (by omega) (by omega)).trans (ready.state.frame a away (fun h => by cases h))
  · apply aead_saved_word call
    intro i hi
    dsimp only
    rw [outputFrame _ (by rw [saved_dist _ _ hi]; omega)
      (capacity.trans (stack_exterior_output call (368 + i) (by omega)))]
    exact ready.state.saved i hi

  · exact ⟨work, decrypted, by rw [setupReplay.decoded_events, open_cipher_arg_events s align counter countGrant, pc, ready.state.stack,
      last.decoded_events], xorTrace, exitPC, effects.stack, stableOutput, offset, count⟩

end Crypto.Poly1305.ARM64
