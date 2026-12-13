import Proofs.Poly1305.X86AeadAuthentication

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline Crypto.Reference
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_reconstruct address_delta write64_cells_outside read8_of_cell)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (byteView byteView_read byteView_write64 read64_write64 savedReg)
open Crypto.ChaCha20 (buffer readBytes buffer_size)
open Crypto.ChaCha20.X86_64 (execute)

def aeadGate (mode : AeadMode) (text capacity : Nat) : Option Nat :=
  match mode with
  | .seal => if capacity < 40 + text then some 1 else none
  | .openPacket => openGateStatus text capacity

theorem accepted_has_tag {mode text capacity} (ok : aeadGate mode text capacity = none) :
    mode = .openPacket → 16 ≤ text := by
  intro h
  subst mode
  change openGateStatus text capacity = none at ok
  by_contra! short
  simp [openGateStatus, short] at ok

theorem accepted_has_room {base mode} (call : AeadInvocation base mode)
    (ok : aeadGate mode call.text.bytes.size call.capacity = none) :
    mode.required call.text.bytes ≤ call.capacity := by
  cases mode
  · change 40 + call.text.bytes.size ≤ call.capacity
    by_contra! small
    simp [aeadGate, small] at ok
  · change 24 + (call.text.bytes.size - 16) ≤ call.capacity
    have enough := accepted_has_tag ok rfl
    by_contra! small
    simp [aeadGate, openGateStatus, Nat.not_lt.mpr enough, small] at ok

def GateTrace {base mode} (call : AeadInvocation base mode) (events : List Event) : Prop :=
  match mode with
  | .seal => SealGateTrace call events
  | .openPacket => OpenGateTrace call events

structure InitializedTrace {base mode} (call : AeadInvocation base mode) (events : List Event) : Prop where
  parts : ∃ gates keyArgs block initArgs initCall,
    events = gates ++ keyArgs ++ block ++ initArgs ++ initCall ∧ gates.length ≤ 22 ∧ GateTrace call gates ∧
    FragmentTrace aeadBlockArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (keyArgsOffset mode)) [keyCounterWrite (aeadWorkspace call.cpu)] keyArgs ∧
    BlockCallTrace base (keyLabel mode) (aeadWorkspace call.cpu) (aeadKey call.cpu).base (aeadNonce call.cpu).base block ∧
    FragmentTrace aeadInitArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (initArgsOffset mode)) [] initArgs ∧
    LeafCallTrace initImage base (initLabel mode) .initialize (aeadWorkspace call.cpu) (aeadWorkspace call.cpu)
      (aeadStatePtr call.cpu) initCall

structure AeadInitializedPrefix {base mode} (call : AeadInvocation base mode)
    (block : Arm64.Memory) (s : Cpu) : Prop where
  initialization : AeadInitialized call s block
  registers : inputRegisters call s
  frame : ∀ p, 268 ≤ (p - (aeadStack call.cpu).base).toNat → s.mem.read p = (pushedMemory call.cpu 6).read p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem aead_success_prefix {base mode} (call : AeadInvocation base mode)
    (ok : aeadGate mode call.text.bytes.size call.capacity = none) :
    ∃ out events block, AeadReplay mode base call.authority call.cpu events out ∧
      AeadInitializedPrefix call block out ∧ InitializedTrace call events := by
  have capacity := accepted_has_room call ok
  have gated : ∃ s first, LinkedReplay (aeadRoutines mode) base call.authority call.cpu first s ∧
      AeadBlockArgs call s ∧ inputRegisters call s ∧ s.mem = pushedMemory call.cpu 6 ∧
      first.length ≤ 22 ∧ GateTrace call first := by
    cases mode
    · obtain ⟨s, first, path, cost, pc, count, _, live, memory, stack, key, nonce, txt, aad, output, trace⟩ := seal_gate_path call
      have fit : 40 + call.text.bytes.size ≤ call.capacity := capacity
      simp only [if_neg (Nat.not_lt.mpr fit)] at pc
      exact ⟨s, first, path, ⟨pc, live, stack, key, nonce⟩, ⟨key, nonce, txt, aad, output, count⟩, memory, Nat.le_trans cost (by decide), trace⟩
    · obtain ⟨s, first, path, cost, gate, trace⟩ := open_gate_path call
      have matching : openGateStatus call.text.bytes.size call.capacity = none := ok
      have pc := gate.pc
      simp only [matching, Option.isSome_none, Bool.false_eq_true, if_false] at pc
      exact ⟨s, first, path, ⟨pc, gate.live, gate.stack, gate.key, gate.nonce⟩,
        ⟨gate.key, gate.nonce, gate.text, gate.aad, gate.output, gate.count matching⟩, gate.memory, cost, trace⟩
  obtain ⟨s, first, path, args, regs, memory, cost, gate⟩ := gated
  obtain ⟨t, middle, keyRun, key, held, frame, keyTrace⟩ := aead_derive_block call path args
  obtain ⟨u, events, block, run, initialized, saved, exterior, initTrace⟩ := aead_initialize_poly1305 call keyRun key
  obtain ⟨keyArgs, keyCall, eqKey, argsKey, keyBody⟩ := keyTrace
  obtain ⟨initArgs, initCall, eqInit, argsInit, initBody⟩ := initTrace
  exact ⟨u, events, block, run, ⟨initialized, (regs.preserved held).preserved saved,
    fun p off => (exterior p (by omega)).trans ((frame p (by omega)).trans (congrArg (fun m : Mem => m.read p) memory))⟩,
    ⟨first, keyArgs, keyCall, initArgs, initCall, eqInit.trans (by rw [eqKey]), cost, gate, argsKey, keyBody,
      argsInit, initBody⟩⟩

theorem aead_cipher_output_distance {base mode} (call : AeadInvocation base mode)
    (capacity : mode.required call.text.bytes ≤ call.capacity) (p : Word)
    (away : ¬(aeadOutput call.cpu call.capacity).Contains p) :
    cipherCount call ≤ (p - targetAddr call).toNat := by
  let r : Region := ⟨targetAddr call, cipherCount call⟩
  have valid : r.Valid := by
    have whole := call.outputExtent
    change (aeadOutput call.cpu call.capacity).base.toNat + call.capacity ≤ 2 ^ 64 at whole
    have minimum : 24 ≤ mode.minimumCapacity := by cases mode <;> decide
    change mode.minimumCapacity + cipherCount call ≤ call.capacity at capacity
    change ((aeadOutput call.cpu call.capacity).base + 24#64).toNat + cipherCount call ≤ 2 ^ 64
    rw [BitVec.toNat_add]
    change (((aeadOutput call.cpu call.capacity).base.toNat + 24) % 2 ^ 64) + cipherCount call ≤ 2 ^ 64
    have wraps := Nat.mod_le ((aeadOutput call.cpu call.capacity).base.toNat + 24) (2 ^ 64)
    omega
  apply caller_outside_delta r valid
  intro inside
  change (targetAddr call).toNat ≤ p.toNat ∧ p.toNat < (targetAddr call).toNat + cipherCount call at inside
  have index : (p - targetAddr call).toNat < cipherCount call := by
    rw [BitVec.toNat_sub_of_le inside.1]
    omega
  exact away ((address_reconstruct (targetAddr call) p) ▸ call.target_contains capacity _ index)

def cipherRecordOffset : AeadMode → Nat
  | .seal => 0xaa
  | .openPacket => 0x7f

set_option maxRecDepth 8192 in
theorem record_checked (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (cipherRecordOffset mode) (recordCipher mode) = true := by
  cases mode <;> decide +kernel

private theorem record_accesses (mode : AeadMode) (s : Cpu) (live : s.ms = none) :
    dataEvents (recordCipher mode) s = some ((match mode with
      | .seal => []
      | .openPacket => [readWord (s.regs.get .r12 + 8#64)]) ++ [writeWord (s.regs.get .rsp + 160#64)]) := by
  cases mode <;> simp only [recordCipher, sealCipherRecord, openCipherRecord, dataEvents, lea_word_accesses, load_word_accesses,
    add_reg_accesses, save_word_accesses, Option.bind_some, Option.map_some, List.nil_append, List.append_nil, List.cons_append]
  all_goals simp (config := {decide := true}) [lea_word_effect, load_word_effect, add_reg_effect, live, Regs.get_set_ne]

def recordTraceData {base mode} (call : AeadInvocation base mode) : List DataAccess :=
  (match mode with
    | .seal => []
    | .openPacket => [readWord ((aeadText call.cpu call.text).base + 8#64)]) ++
    [writeWord (aeadWorkspace call.cpu + 160#64)]

def RecordTrace {base mode} (call : AeadInvocation base mode) (events : List Event) : Prop :=
  FragmentTrace (recordCipher mode) (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (cipherRecordOffset mode))
    (recordTraceData call) events

private theorem record_address (s : Cpu) : aeadWorkspace s + 160#64 = (aeadStack s).base + 296#64 := by
  rw [aead_workspace, BitVec.add_assoc]
  rfl

private theorem record_grants {base mode} (call : AeadInvocation base mode) {s : Cpu}
    (live : s.ms = none) (stack : s.regs.get .rsp = aeadWorkspace call.cpu) (held : inputRegisters call s) :
    DataGrants call.authority (recordCipher mode) s := by
  apply data_grants_of_events (record_accesses mode s live)
  intro access member
  have write : DataPermitted call.authority (writeWord (s.regs.get .rsp + 160#64)) := by
    apply word_write_permitted
    intro i hi
    rw [stack, record_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_write (296 + i) (by omega)
  cases mode
  · obtain rfl := List.mem_singleton.mp member
    exact write
  · rcases List.mem_cons.mp member with rfl | head
    · apply word_read_permitted
      intro i hi
      rw [held.2.2.1]
      exact call.header_read _ (by simp [aeadReads, aeadText]) call.text_header 8 (by change 8 + 8 ≤ 24; decide) i hi
    · obtain rfl := List.mem_singleton.mp head
      exact write

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem aead_record_cipher {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s)
    (pc : s.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (cipherRecordOffset mode))
    (live : s.ms = none) (stack : s.regs.get .rsp = aeadWorkspace call.cpu) (regs : inputRegisters call s) :
    ∃ out events, AeadReplay mode base call.authority call.cpu events out ∧ AbsorbSetup call .associated out ∧
      inputRegisters call out ∧ cipherSource .openPacket out = ciphertextAddress call ∧
      (∀ p, 8 ≤ (p - ((aeadStack call.cpu).base + 296#64)).toNat → out.mem.read p = s.mem.read p) ∧
      ∃ tail, events = first ++ tail ∧ RecordTrace call tail := by
  let out := execute (recordCipher mode) s
  obtain ⟨nextPC, running, memory, gpr⟩ := cipher_record_effect mode s live
  change out.rip = _ at nextPC
  change out.mem = _ at memory
  change out.regs = _ at gpr
  obtain ⟨observed, front, fragment⟩ := prior.fragment call (record_checked mode) pc (record_grants call live stack regs) running
  have recorded : recordedCipher mode s = ciphertextAddress call := by
    cases mode
    · change s.regs.get .r14 + 24#64 = targetAddr call
      rw [regs.2.2.2.2.1]
      rfl
    · exact prior.seal_source call regs.2.2.1
  have afterStack : out.regs.get .rsp = aeadWorkspace call.cpu := by
    rw [gpr, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    exact stack
  have same (i : Fin 6) : out.regs.get (savedReg i) = s.regs.get (savedReg i) := by
    have disjoint : ∀ j : Fin 6, GPR.rax ≠ savedReg j := by decide
    rw [gpr, Regs.get_set_ne _ _ _ _ (disjoint i)]
  refine ⟨out, _, front, ⟨?_, running, afterStack⟩, regs.preserved same, ?_, ?_, ⟨observed, rfl, ?_⟩⟩
  · rw [nextPC, pc, BitVec.add_assoc]
    cases mode <;> rfl
  · change out.mem.readSize .q (out.regs.get .rsp + 160#64) = _
    rw [memory, afterStack, stack, read64_write64, recorded]
  · intro p off
    change (byteView out.mem).read8 p = (byteView s.mem).read8 p
    apply read8_of_cell
    rw [memory, byteView_write64, stack, record_address, write64_cells_outside _ _ _ _ off]
  · apply FragmentTrace.of_replay fragment pc running
    rw [record_accesses mode s live, stack, regs.2.2.1]
    cases mode <;> rfl

def CiphertextSetupTrace {base mode} (call : AeadInvocation base mode) (events : List Event) : Prop :=
  match mode with
  | .seal => ∃ args body, events = args ++ body ∧
      FragmentTrace (cipherArgs .seal) (routineAddress base .seal + 0x70#64) (cipherTraceData call) args ∧
      CipherCallTrace base (cipherLabel .seal) (aeadWorkspace call.cpu) (aeadKey call.cpu).base
        (aeadNonce call.cpu).base (sourceAddr call) (targetAddr call) (cipherCount call) body
  | .openPacket => events = []

structure AuthStartTrace {base mode} (call : AeadInvocation base mode) (events : List Event) : Prop where
  parts : ∃ initial cipher ptr, events = initial ++ cipher ++ ptr ∧ InitializedTrace call initial ∧
    CiphertextSetupTrace call cipher ∧ RecordTrace call ptr

structure AuthStart {base mode} (call : AeadInvocation base mode) (block : Arm64.Memory)
    (ciphertext : ByteArray) (s : Cpu) : Prop where
  ready : AbsorbSetup call .associated s
  inputs : AuthenticationInputs call ciphertext s
  state : AeadPolyState (byteView s.mem) (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block) 0
  derived : readBytes block (aeadWorkspace call.cpu) 32 =
    EthLib.Cryptography.ChaCha20Poly1305.poly1305Key call.key call.nonce
  encrypted : mode = .seal → chacha20Xor call.key 1 call.nonce call.text.bytes = .ok ciphertext
  opening : mode = .openPacket → ciphertext = sealedCiphertext call.text.bytes
  frame : ∀ p, 304 ≤ (p - (aeadStack call.cpu).base).toNat →
    (mode = .seal → cipherCount call ≤ (p - targetAddr call).toNat) →
    s.mem.read p = (pushedMemory call.cpu 6).read p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem aead_start_mac {base mode} (call : AeadInvocation base mode)
    (ok : aeadGate mode call.text.bytes.size call.capacity = none) :
    ∃ out events block ciphertext, AeadReplay mode base call.authority call.cpu events out ∧
      AuthStart call block ciphertext out ∧ AuthStartTrace call events := by
  have capacity := accepted_has_room call ok
  obtain ⟨s, first, block, prior, init, initTrace⟩ := aead_success_prefix call ok
  have derived := key_block_bytes _ _ call.key call.nonce init.initialization.derived
  have initial : AeadPolyState (byteView s.mem) (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block) 0 := by
    rw [init.initialization.state]
    exact AeadPolyState.initialized _ _ _
  have midpoint : ∃ t events ciphertext, AeadReplay mode base call.authority call.cpu events t ∧
      t.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (cipherRecordOffset mode) ∧
      t.ms = none ∧ t.regs.get .rsp = aeadWorkspace call.cpu ∧ inputRegisters call t ∧
      ciphertext.size = cipherCount call ∧
      messageAt (byteView t.mem) (ciphertextAddress call) (cipherCount call) = ciphertext ∧
      (mode = .seal → chacha20Xor call.key 1 call.nonce call.text.bytes = .ok ciphertext) ∧
      (mode = .openPacket → ciphertext = sealedCiphertext call.text.bytes) ∧
      AeadPolyState (byteView t.mem) (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block) 0 ∧
      (∀ p, 280 ≤ (p - (aeadStack call.cpu).base).toNat →
        (mode = .seal → cipherCount call ≤ (p - targetAddr call).toNat) →
        t.mem.read p = (pushedMemory call.cpu 6).read p) ∧
      ∃ middle, events = first ++ middle ∧ CiphertextSetupTrace call middle := by
    cases mode
    · have atCipher : s.rip = routineAddress base .seal + 0x70#64 := by
        rw [init.initialization.pc, resume, callPC, BitVec.add_assoc]
        rfl
      obtain ⟨t, args, body, ran, _, _, _, returned, running, stack, saved, encrypted, exterior, cipherArgsTrace, cipherTrace⟩ :=
        aead_run_cipher call prior atCipher init.initialization.live init.initialization.stack
          init.registers (by intro h; contradiction) capacity
      have atRecord : t.rip = routineAddress base .seal + 0xaa#64 := by
        rw [returned, resume, callPC, BitVec.add_assoc]
        rfl
      let ciphertext := buffer (byteView t.mem) (targetAddr call) (cipherCount call)
      refine ⟨t, _, ciphertext, ran, atRecord, running, stack, saved, buffer_size _ _ _, rfl,
        fun _ => encrypted, fun h => by contradiction, initial.preserved ?_, ?_,
        ⟨args ++ body, by rw [List.append_assoc], ⟨args, body, rfl, cipherArgsTrace, cipherTrace⟩⟩⟩
      · intro i hi
        let p := aeadStatePtr call.cpu + BitVec.ofNat 64 i
        have off : 136 ≤ (p - (aeadStack call.cpu).base).toNat := by
          rw [show p = aeadStatePtr call.cpu + BitVec.ofNat 64 i from rfl, aead_state_address, BitVec.add_assoc, address_delta, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
          omega
        have owns : (aeadStack call.cpu).Contains p := by
          rw [show p = aeadStatePtr call.cpu + BitVec.ofNat 64 i from rfl, aead_state_address, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact caller_region_contains_offset _ call.stackExtent (200 + i) (by change 200 + i < 352; omega)
        exact congrArg (fun b => some (none, b))
          (exterior p off (.inl (by rw [show p = aeadStatePtr call.cpu + BitVec.ofNat 64 i from rfl, aead_state_address, BitVec.add_assoc, address_delta, ← BitVec.ofNat_add, BitVec.toNat_ofNat]; omega)) (aead_cipher_output_distance call capacity p (fun h => call.stackOutput _ ⟨owns, h⟩)))
      · intro p off away
        exact (exterior p (by omega) (.inr off) (away rfl)).trans (init.frame p (by omega))
    · have atRecord : s.rip = routineAddress base .openPacket + 0x7f#64 := by
        rw [init.initialization.pc, resume, callPC, BitVec.add_assoc]
        rfl
      have length : (sealedCiphertext call.text.bytes).size = cipherCount call := by
        rw [sealedCiphertext, ByteArray.size_extract, Nat.min_eq_left (Nat.sub_le ..), Nat.sub_zero]
        rfl
      exact ⟨s, first, sealedCiphertext call.text.bytes, prior, atRecord, init.initialization.live, init.initialization.stack,
        init.registers, length, prior.cipher_bytes call, fun h => by contradiction, fun _ => rfl, initial,
        fun p off _ => init.frame p (by omega), ⟨[], by simp, rfl⟩⟩
  obtain ⟨t, events, ciphertext, path, pc, live, stack, regs, size, bytes, encrypted, opening, poly, exterior, middle, midEq, mid⟩ := midpoint
  obtain ⟨out, sequence, run, ready, held, pointer, kept, ptr, eq, recTrace⟩ := aead_record_cipher call path pc live stack regs
  refine ⟨out, sequence, block, ciphertext, run, ⟨ready, ⟨held, ready.stack, ready.live, pointer, size, ?_⟩,
    poly.preserved ?_, derived, encrypted, opening, ?_⟩,
    ⟨first, middle, ptr, eq.trans (by rw [midEq]), initTrace, mid, recTrace⟩⟩
  · rw [← bytes]
    apply messageAt_congr
    intro i hi
    have owns : ¬ (aeadStack call.cpu).Contains (ciphertextAddress call + BitVec.ofNat 64 i) := by
      intro h
      cases mode
      · exact call.stackOutput _ ⟨h, call.target_contains capacity i hi⟩
      · exact call.stackInputs _ (by simp [aeadInputs]) _ ⟨h, call.source_contains i hi⟩
    have off := caller_outside_delta _ call.stackExtent _ owns
    change 352 ≤ _ at off
    simp only [byteView_read]
    apply kept
    rw [copy_offset_distance _ _ 296 (by omega)]
    omega
  · intro i hi
    let p := aeadStatePtr call.cpu + BitVec.ofNat 64 i
    apply congrArg (fun b => some (none, b))
    apply kept
    rw [aead_state_address,
      sub_stack_offset (aeadStack call.cpu).base 200 i 296 (by omega) (by decide)]
    omega
  · intro p off away
    apply Eq.trans (kept p _) (exterior p (by omega) away)
    rw [copy_offset_distance _ _ 296 (by omega)]
    omega

end Crypto.Poly1305.X86_64
