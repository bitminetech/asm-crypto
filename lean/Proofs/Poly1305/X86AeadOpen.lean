import Proofs.Poly1305.X86AeadOutput

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline Crypto.Reference
open Crypto.ARM64.Imported (bv_add_sub_add_left)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (byteView byteView_write64 Event)
open Crypto.ChaCha20 (buffer buffer_size)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.ARM64 (aeadOutputHeader)

def opensAuthenticated {base} (call : AeadInvocation base .openPacket) : Prop :=
  expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes

instance {base} (call : AeadInvocation base .openPacket) : Decidable (opensAuthenticated call) :=
  inferInstanceAs (Decidable (expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes))

def OpenOutputTrace {base} (call : AeadInvocation base .openPacket) (events : List Event) : Prop :=
  let p := (aeadOutput call.cpu call.capacity).base
  FragmentTrace openOutput (routineAddress base .openPacket + 0x191#64)
    [writeWord (p + 8#64), writeWord (p + 16#64)] events

structure OpenFinishTrace {base} (call : AeadInvocation base .openPacket) (events : List Event) : Prop where
  parts : ∃ verify args cipher output, events = verify ++ args ++ cipher ++ output ∧ VerifyTrace call verify ∧
    if opensAuthenticated call then
      FragmentTrace (cipherArgs .openPacket) (routineAddress base .openPacket + 0x157#64) (cipherTraceData call) args ∧
      CipherCallTrace base .openCipher (aeadWorkspace call.cpu) (aeadKey call.cpu).base (aeadNonce call.cpu).base
        (sourceAddr call) (targetAddr call) (cipherCount call) cipher ∧
      OpenOutputTrace call output
    else args = [] ∧ cipher = [] ∧ output = []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem aead_finish_open {base s first ciphertext} (call : AeadInvocation base .openPacket)
    (prior : AeadReplay .openPacket base call.authority call.cpu first s) (ready : TagReady call ciphertext s)
    (ok : aeadGate .openPacket call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay .openPacket base call.authority call.cpu (first ++ events) out ∧ AeadExitReady call out ∧ OpenFinishTrace call events := by
  obtain ⟨t, compared, verified, branch, live, status, memory, inputs, verifyTrace⟩ := aead_verify_tag call prior ready ok
  have room := accepted_has_room call ok
  have has := accepted_has_tag ok rfl
  have sealed := ready.opening rfl
  have bounds := AeadMode.valid_lengths .openPacket call.aad.bytes call.text.bytes call.aad_count_fits call.counter
  have cipherSize : (sealedCiphertext call.text.bytes).size = cipherCount call := sealed ▸ ready.inputs.length
  have lengths : EthLib.Cryptography.ChaCha20Poly1305.checkLengths call.aad.bytes.size
      (sealedCiphertext call.text.bytes).size = .ok () := by rw [cipherSize]; exact bounds
  have frame (p : Word) (outside : 304 ≤ (p - (aeadStack call.cpu).base).toNat) :
      t.mem.read p = (pushedMemory call.cpu 6).read p := by
    rw [memory]
    exact ready.frame p outside (by intro h; cases h)
  by_cases accepted : expectedTag call ciphertext = sealedTag call.text.bytes
  · rw [if_pos accepted] at branch
    obtain ⟨u, args, cipher, decrypted, _, _, _, returned, running, stack, held, plain, exterior, cipherArgsTrace, cipherTrace⟩ :=
      aead_run_cipher call verified branch live inputs.stack inputs.registers (fun _ => inputs.pointer) room
    let plaintext := buffer (byteView u.mem) (targetAddr call) (cipherCount call)
    have pc : u.rip = routineAddress base .openPacket + 0x191#64 := by
      rw [returned, resume, callPC, BitVec.add_assoc]
      rfl
    have reference : aeadReference call = .ok ⟨call.capacity, 24, plaintext⟩ :=
      open_from_calls call.key call.nonce call.text call.aad call.capacity has room lengths
        (expectedTag call ciphertext) (by rw [← sealed]; rfl) accepted plaintext plain
    have size : plaintext.size = cipherCount call := buffer_size _ _ _
    have enough : 24 + plaintext.size ≤ call.capacity := size.symm ▸ room
    have before (p : Word) (outside : 304 ≤ (p - (aeadStack call.cpu).base).toNat)
        (away : plaintext.size ≤ (p - targetAddr call).toNat) :
        u.mem.read p = (pushedMemory call.cpu 6).read p := by
      rw [size] at away
      exact (exterior p (by omega) (.inr (by omega)) away).trans (frame p outside)
    have cap : (byteView u.mem).read64 (aeadOutput call.cpu call.capacity).base = BitVec.ofNat 64 call.capacity := by
      apply initial_capacity_word call
      intro i hi
      have preservedCap := call.capacityHeader
      apply before _ ((by decide : 304 ≤ 352).trans (output_cap_off_stack call (by omega)))
      let p := (aeadOutput call.cpu call.capacity).base
      change plaintext.size ≤ (p + BitVec.ofNat 64 i - (p + 24#64)).toNat
      rw [bv_add_sub_add_left]
      change plaintext.size ≤ (2 ^ 64 - 24 + i % 2 ^ 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      have := call.capacityFits
      omega
    have payload : messageAt (byteView u.mem) (targetAddr call) plaintext.size = plaintext := by
      rw [size]
      rfl
    have grants : DataGrants call.authority openOutput u := by
      apply data_grants_of_events (open_output_accesses u running)
      intro a member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [held.2.2.2.2.1]
        exact aead_output_write call 8 (by omega)
      · rw [held.2.2.2.2.1]
        exact aead_output_write call 16 (by omega)
    obtain ⟨whereTo, alive, rsp, code, written⟩ := open_output_effect u running
    have checked : checkFragment decryptInstructions 0x191 openOutput = true := by decide +kernel
    obtain ⟨finish, run, fragment⟩ := decrypted.fragment call checked pc grants alive
    let out := execute openOutput u
    have after : out.rip = routineAddress base .openPacket + 0x1a2#64 := by
      change (execute openOutput u).rip = _
      rw [whereTo, pc, BitVec.add_assoc]
      rfl
    have exactBytes : byteView out.mem = aeadOutputHeader (byteView u.mem) (aeadOutput call.cpu call.capacity).base
        (BitVec.ofNat 64 plaintext.size) := by
      change byteView (execute openOutput u).mem = _
      rw [written, byteView_write64, byteView_write64, held.2.2.2.2.1, held.2.2.2.2.2, size]
      rfl
    refine ⟨out, compared ++ args ++ cipher ++ finish, by simpa only [List.append_assoc] using run,
      aead_output_ready call u.mem after alive (rsp.trans stack) code plaintext enough payload reference cap exactBytes before,
      ⟨compared, args, cipher, finish, rfl, verifyTrace, ?_⟩⟩
    have authentic : opensAuthenticated call := by
      change expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes
      rwa [← sealed]
    rw [if_pos authentic]
    refine ⟨cipherArgsTrace, cipherTrace, ?_⟩
    apply FragmentTrace.of_replay fragment pc alive
    rw [open_output_accesses _ running, held.2.2.2.2.1]
  · rw [if_neg accepted] at branch
    have rejected : aeadReference call = .authenticationFailed :=
      chacha20_open_bad_tag _ _ _ _ _ has room lengths (by rw [← sealed]; exact accepted)
    refine ⟨t, compared, verified, aead_exit_without_output call branch live inputs.stack frame ?_ ?_, ⟨compared, [], [], [], by simp, verifyTrace, ?_⟩⟩
    · rw [rejected, status]
      rfl
    · rw [rejected]
      rfl
    · have authentic : ¬opensAuthenticated call := by
        change ¬(expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes)
        rwa [← sealed]
      rw [if_neg authentic]
      exact ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem aead_rejected_entry {base mode} (call : AeadInvocation base mode) {code}
    (fail : aeadGate mode call.text.bytes.size call.capacity = some code) :
    ∃ out events, AeadReplay mode base call.authority call.cpu events out ∧ AeadExitReady call out ∧ events.length ≤ 22 ∧ GateTrace call events := by
  cases mode
  · by_cases small : call.capacity < 40 + call.text.bytes.size
    · obtain ⟨out, events, replay, cost, pc, _, status, live, memory, stack, _, _, _, _, _, gateTrace⟩ := seal_gate_path call
      have short : call.capacity < AeadMode.seal.required call.text.bytes := small
      have ref := AeadMode.reference_small .seal call.key call.nonce call.text call.aad call.capacity (by intro h; cases h) short
      rw [if_pos small] at pc
      refine ⟨out, events, .poly replay, aead_exit_without_output call pc live stack ?_ ?_ ?_, Nat.le_trans cost (by decide), gateTrace⟩
      · intro p _
        exact congrArg (fun m : Mem => m.read p) memory
      · change aeadReference call = .bufferTooSmall at ref
        rw [ref, status]
        rfl
      · change aeadReference call = .bufferTooSmall at ref
        rw [ref]
        rfl
    · simp [aeadGate, small] at fail
  · obtain ⟨out, events, replay, cost, gate, gateTrace⟩ := open_gate_path call
    have fails : openGateStatus call.text.bytes.size call.capacity = some code := fail
    have pc := gate.pc
    simp only [fails, Option.isSome_some, if_true] at pc
    have status := gate.status code fails
    have frame : ∀ p, 304 ≤ (p - (aeadStack call.cpu).base).toNat →
        out.mem.read p = (pushedMemory call.cpu 6).read p := fun p _ =>
      congrArg (fun m : Mem => m.read p) gate.memory
    by_cases short : call.text.bytes.size < 16
    · have ref : aeadReference call = .authenticationFailed := chacha20_open_short _ _ _ _ _ short
      have num : code = 6 := by simpa [openGateStatus, short] using fails.symm
      refine ⟨out, events, .poly replay, aead_exit_without_output call pc gate.live gate.stack frame ?_ ?_, cost, gateTrace⟩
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
      refine ⟨out, events, .poly replay, aead_exit_without_output call pc gate.live gate.stack frame ?_ ?_, cost, gateTrace⟩
      · rw [ref, status, num]
        rfl
      · rw [ref]
        rfl

end Crypto.Poly1305.X86_64
