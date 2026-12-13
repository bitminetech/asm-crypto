import Proofs.Poly1305.RISCV64AeadOutput

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline Crypto.Reference
open Crypto.RISCV64 (CPU Access)
open Crypto.ARM64.Imported (bv_add_sub_add_left)
open Crypto.ChaCha20 (buffer buffer_size)

theorem aead_exit_without_output {base mode s} (call : AeadInvocation base mode)
    (pc : s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (aeadExitOffset mode))
    (stack : s.reg 2#5 = aeadWorkspace call.cpu)
    (memory : ∀ p, 432 ≤ (p - (aeadStack call.cpu).base).toNat → s.mem.cells p = (savedFrame call.cpu).cells p)
    (status : (aeadReference call).status = some (s.reg 10#5).toNat)
    (none : (aeadReference call).output = Option.none) : AeadExitReady call s := by
  refine ⟨⟨pc, stack, return_saved_word call s.mem (fun p h _ => memory p h)⟩, status, ?_, ?_⟩
  · intro output eq
    rw [none] at eq
    contradiction
  · intro p outside _
    exact (memory p (by omega)).trans (saved_frame_exterior call p outside)

def opensAuthenticated {base} (call : AeadInvocation base .openPacket) : Prop :=
  expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes

instance {base} (call : AeadInvocation base .openPacket) : Decidable (opensAuthenticated call) :=
  inferInstanceAs (Decidable (expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes))

structure OpenFinishTrace {base} (call : AeadInvocation base .openPacket) (events : List (List Access)) : Prop where
  parts : ∃ verify args cipher header, events = verify ++ args ++ cipher ++ header ∧ VerifyTrace call verify ∧
    if opensAuthenticated call then
      FragmentTrace openCipherArgs (routineAddress base .openPacket + 0xe0#64) (cipherTraceRegisters call) args ∧
      CipherCallTrace base .openCipher (aeadWorkspace call.cpu) (aeadKey call.cpu).base (aeadNonce call.cpu).base
        (sourceAddr call) (targetAddr call) (cipherCount call) cipher ∧
      FragmentTrace openHeader (routineAddress base .openPacket + 0xf8#64) [(21#5, (aeadOutput call.cpu call.capacity).base)] header
    else args = [] ∧ cipher = [] ∧ header = []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem aead_finish_open {base s first ciphertext} (call : AeadInvocation base .openPacket)
    (prior : AeadReplay .openPacket base call.cpu first s) (ready : TagReady call ciphertext s)
    (ok : aeadGate .openPacket call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay .openPacket base call.cpu (first ++ events) out ∧ AeadExitReady call out ∧ OpenFinishTrace call events := by
  obtain ⟨t, compared, verified, branch, status, memory, inputs, verifyTrace⟩ := aead_verify_tag call prior ready ok
  have room := accepted_has_room call ok
  have has := accepted_has_tag ok rfl
  have sealed := ready.opening rfl
  have bounds := AeadMode.valid_lengths .openPacket call.aad.bytes call.text.bytes call.aad_count_fits call.counter
  have cipherSize : (sealedCiphertext call.text.bytes).size = cipherCount call := sealed ▸ ready.inputs.length
  have lengths : EthLib.Cryptography.ChaCha20Poly1305.checkLengths call.aad.bytes.size
      (sealedCiphertext call.text.bytes).size = .ok () := by rw [cipherSize]; exact bounds
  have frame (p : Word) (outside : 432 ≤ (p - (aeadStack call.cpu).base).toNat) :
      t.mem.cells p = (savedFrame call.cpu).cells p := by
    rw [memory]
    exact ready.frame p outside (by intro h; cases h)
  by_cases accepted : expectedTag call ciphertext = sealedTag call.text.bytes
  · rw [if_pos accepted] at branch
    obtain ⟨u, args, cipher, decrypted, _, _, _, returned, held, count, _, plain, exterior, cipherArgsTrace, cipherTrace⟩ :=
      aead_run_cipher call verified branch inputs.arguments inputs.count (fun _ => inputs.pointer) room
    let plaintext := buffer u.mem (targetAddr call) (cipherCount call)
    have pc : u.pc = routineAddress base .openPacket + 0xf8#64 := by
      rw [returned, resume, callPC, BitVec.add_assoc]
      rfl
    have reference : aeadReference call = .ok ⟨call.capacity, 24, plaintext⟩ :=
      open_from_calls call.key call.nonce call.text call.aad call.capacity has room lengths
        (expectedTag call ciphertext) (by rw [← sealed]; rfl) accepted plaintext plain
    have before (p : Word) (outside : 432 ≤ (p - (aeadStack call.cpu).base).toNat)
        (away : outputBytes call ≤ (p - targetAddr call).toNat) :
        u.mem.cells p = (savedFrame call.cpu).cells p :=
      (exterior p (by omega) (.inr (by omega)) away).trans (frame p outside)
    have preservedCap := call.capacityHeader
    have cap : u.mem.read64 (aeadOutput call.cpu call.capacity).base = BitVec.ofNat 64 call.capacity := by
      apply initial_capacity_word call
      intro i hi
      apply before _ ((by decide : 432 ≤ 544).trans (output_cap_off_stack call (by omega)))
      let p := (aeadOutput call.cpu call.capacity).base
      change cipherCount call ≤ (p + BitVec.ofNat 64 i - (p + 24#64)).toNat
      rw [bv_add_sub_add_left]
      change cipherCount call ≤ (2 ^ 64 - 24 + i % 2 ^ 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      have extent : 24 + cipherCount call ≤ call.capacity := room
      have := call.capacityFits
      omega
    have size : plaintext.size = outputBytes call := buffer_size _ _ _
    have payload : messageAt u.mem (targetAddr call) plaintext.size = plaintext := by
      rw [size]
      rfl
    obtain ⟨out, finish, run, result, headerTrace⟩ := aead_finish_output call decrypted held pc (count.trans inputs.count) room
      plaintext size payload reference cap before
    have authorized : opensAuthenticated call := by unfold opensAuthenticated; rwa [← sealed]
    exact ⟨out, compared ++ args ++ cipher ++ finish, by simpa only [List.append_assoc] using run, result,
      ⟨compared, args, cipher, finish, rfl, verifyTrace, if_pos authorized ▸ ⟨cipherArgsTrace, cipherTrace, headerTrace⟩⟩⟩
  · rw [if_neg accepted] at branch
    have rejected : aeadReference call = .authenticationFailed :=
      chacha20_open_bad_tag _ _ _ _ _ has room lengths (by rw [← sealed]; exact accepted)
    refine ⟨t, compared, verified, aead_exit_without_output call branch inputs.arguments.stack frame ?_ ?_, ?_⟩
    · rw [rejected, status]
      rfl
    · rw [rejected]
      rfl
    · have refused : ¬opensAuthenticated call := by unfold opensAuthenticated; rwa [← sealed]
      exact ⟨compared, [], [], [], by simp, verifyTrace, by simp [refused]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem aead_rejected_entry {base mode} (call : AeadInvocation base mode) {code}
    (fail : aeadGate mode call.text.bytes.size call.capacity = some code) :
    ∃ out events, AeadReplay mode base call.cpu events out ∧ AeadExitReady call out ∧ events.length ≤ 30 ∧ GateTrace call events := by
  cases mode
  · by_cases small : call.capacity < 40 + call.text.bytes.size
    · obtain ⟨out, events, replay, gateCost, pc, status, _, memory, regs, gateTrace⟩ := seal_gate_path call
      have short : call.capacity < AeadMode.seal.required call.text.bytes := small
      have ref := AeadMode.reference_small .seal call.key call.nonce call.text call.aad call.capacity (by intro h; cases h) short
      rw [if_pos small] at pc
      refine ⟨out, events, .poly replay, aead_exit_without_output call pc regs.stack ?_ ?_ ?_, gateCost.trans (by decide), gateTrace⟩
      · intro p _
        exact congrArg (fun m : Arm64.Memory => m.cells p) memory
      · change aeadReference call = .bufferTooSmall at ref
        rw [ref, status]
        rfl
      · change aeadReference call = .bufferTooSmall at ref
        rw [ref]
        rfl
    · simp [aeadGate, small] at fail
  · obtain ⟨out, events, replay, gateCost, gate, gateTrace⟩ := open_gate_path call
    have fails : openGateStatus call.text.bytes.size call.capacity = some code := fail
    have pc := gate.pc
    simp only [fails, Option.isSome_some, if_true] at pc
    have status := gate.failed code fails
    have frame : ∀ p, 432 ≤ (p - (aeadStack call.cpu).base).toNat →
        out.mem.cells p = (savedFrame call.cpu).cells p := fun p _ =>
      congrArg (fun m : Arm64.Memory => m.cells p) gate.memory
    by_cases short : call.text.bytes.size < 16
    · have ref : aeadReference call = .authenticationFailed := chacha20_open_short _ _ _ _ _ short
      have num : code = 6 := by simpa [openGateStatus, short] using fails.symm
      refine ⟨out, events, .poly replay, aead_exit_without_output call pc gate.arguments.stack frame ?_ ?_, gateCost, gateTrace⟩
      · rw [ref, status, num]
        rfl
      · rw [ref]
        rfl
    · have small : call.capacity < 24 + (call.text.bytes.size - 16) := by
        by_contra! enough
        simp [openGateStatus, short, Nat.not_lt.mpr enough] at fails
      have has : AeadMode.openPacket.hasTag call.text.bytes := fun _ => Nat.le_of_not_lt short
      have ref : aeadReference call = .bufferTooSmall :=
        AeadMode.reference_small .openPacket call.key call.nonce call.text call.aad call.capacity has small
      have num : code = 1 := by simpa [openGateStatus, short, small] using fails.symm
      refine ⟨out, events, .poly replay, aead_exit_without_output call pc gate.arguments.stack frame ?_ ?_, gateCost, gateTrace⟩
      · rw [ref, status, num]
        rfl
      · rw [ref]
        rfl

end Crypto.Poly1305.RISCV64
