import Proofs.Poly1305.RISCV64AeadAuthentication

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline Crypto.Reference
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_reconstruct address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ChaCha20 (buffer readBytes buffer_size)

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

def savedFrame (s : CPU) : Arm64.Memory :=
  writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

def GateTrace {base mode} (call : AeadInvocation base mode) (events : List (List Access)) : Prop :=
  match mode with
  | .seal => SealGateTrace call events
  | .openPacket => OpenGateTrace call events

structure InitializedTrace {base mode} (call : AeadInvocation base mode) (events : List (List Access)) : Prop where
  parts : ∃ gates keyArgs block initArgs initCall,
    events = gates ++ keyArgs ++ block ++ initArgs ++ initCall ∧ gates.length ≤ 30 ∧ GateTrace call gates ∧
    FragmentTrace aeadBlockArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (keyArgsOffset mode)) [(2#5, aeadWorkspace call.cpu)] keyArgs ∧
    BlockCallTrace base (keyLabel mode) (aeadWorkspace call.cpu) (aeadKey call.cpu).base (aeadNonce call.cpu).base block ∧
    FragmentTrace aeadInitArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (initArgsOffset mode)) [] initArgs ∧
    LeafCallTrace initProgram base (initLabel mode) .initialize
      [(2#5, aeadWorkspace call.cpu), (11#5, aeadStatePtr call.cpu), (10#5, aeadWorkspace call.cpu)] initCall

structure AeadInitializedPrefix {base mode} (call : AeadInvocation base mode) (block : Arm64.Memory) (s : CPU) : Prop where
  initialization : AeadInitialized call s block
  count : s.reg 22#5 = BitVec.ofNat 64 (cipherCount call)
  frame : ∀ p, 404 ≤ (p - (aeadStack call.cpu).base).toNat → s.mem.cells p = (savedFrame call.cpu).cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem aead_success_prefix {base mode} (call : AeadInvocation base mode)
    (ok : aeadGate mode call.text.bytes.size call.capacity = none) :
    ∃ out events block, AeadReplay mode base call.cpu events out ∧ AeadInitializedPrefix call block out ∧ InitializedTrace call events := by
  have capacity := accepted_has_room call ok
  have gated : ∃ s first, LinkedReplay (aeadRoutines mode) base call.cpu first s ∧
      GateArguments call s ∧ s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (keyArgsOffset mode) ∧
      s.reg 22#5 = BitVec.ofNat 64 (cipherCount call) ∧ s.mem = savedFrame call.cpu ∧
      first.length ≤ 30 ∧ GateTrace call first := by
    cases mode
    · obtain ⟨s, first, path, cost, pc, status, count, memory, args, gateTrace⟩ := seal_gate_path call
      have fit : 40 + call.text.bytes.size ≤ call.capacity := capacity
      simp only [if_neg (Nat.not_lt.mpr fit)] at pc
      exact ⟨s, first, path, args, pc, count, memory, Nat.le_trans cost (by decide), gateTrace⟩
    · obtain ⟨s, first, path, cost, gate, gateTrace⟩ := open_gate_path call
      have matching : openGateStatus call.text.bytes.size call.capacity = none := ok
      have pc := gate.pc
      simp only [matching, Option.isSome_none, Bool.false_eq_true, if_false] at pc
      exact ⟨s, first, path, gate.arguments, pc, gate.count matching, gate.memory, cost, gateTrace⟩
  obtain ⟨s, first, run, args, pc, count, memory, gateCost, gateTrace⟩ := gated
  obtain ⟨t, middle, blockRan, key, sameCount, sameFrame, keyTrace⟩ := aead_derive_block call run args pc memory
  obtain ⟨u, events, initialized, state, finalCount, finalFrame, initTrace⟩ := aead_initialize_poly1305 call blockRan key
  obtain ⟨keyArgs, block, keyEvents, argsTrace, blockTrace⟩ := keyTrace
  obtain ⟨initArgs, init, initEvents, initArgTrace, initCallTrace⟩ := initTrace
  exact ⟨u, events, t.mem, initialized, ⟨state, finalCount.trans (sameCount.trans count),
    fun p hi => (finalFrame p (by omega)).trans ((sameFrame p (by omega)).trans (congrArg (fun m : Arm64.Memory => m.cells p) memory))⟩,
    ⟨first, keyArgs, block, initArgs, init, initEvents.trans (by rw [keyEvents]), gateCost, gateTrace,
      argsTrace, blockTrace, initArgTrace, initCallTrace⟩⟩

private theorem open_record_accesses (s : CPU) :
    dataEvents openCipherRecord s = [.read (s.reg 19#5 + 8#64) .double] := by
  simp (config := {decide := true}) [openCipherRecord, dataEvents, scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step]

private theorem open_record_checked : checkFragment decryptInstructions 0x60 openCipherRecord = true := by
  decide +kernel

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

def CiphertextSetupTrace {base mode} (call : AeadInvocation base mode) (events : List (List Access)) : Prop :=
  match mode with
  | .seal => ∃ args body, events = args ++ body ∧
      FragmentTrace sealCipherArgs (routineAddress base .seal + 0x56#64) (cipherTraceRegisters call) args ∧
      CipherCallTrace base .sealCipher (aeadWorkspace call.cpu) (aeadKey call.cpu).base (aeadNonce call.cpu).base
        (sourceAddr call) (targetAddr call) (cipherCount call) body
  | .openPacket => FragmentTrace openCipherRecord (routineAddress base .openPacket + 0x60#64)
      [(19#5, (aeadText call.cpu call.text).base)] events

structure AuthStartTrace {base mode} (call : AeadInvocation base mode) (events : List (List Access)) : Prop where
  parts : ∃ first last, events = first ++ last ∧ InitializedTrace call first ∧ CiphertextSetupTrace call last

structure AuthStart {base mode} (call : AeadInvocation base mode) (block : Arm64.Memory)
    (ciphertext : ByteArray) (s : CPU) : Prop where
  ready : AbsorbSetup call .associated s
  inputs : AuthenticationInputs call ciphertext s
  state : AeadPolyState s.mem (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block) 0
  derived : readBytes block (aeadWorkspace call.cpu) 32 =
    EthLib.Cryptography.ChaCha20Poly1305.poly1305Key call.key call.nonce
  encrypted : mode = .seal → chacha20Xor call.key 1 call.nonce call.text.bytes = .ok ciphertext
  opening : mode = .openPacket → ciphertext = sealedCiphertext call.text.bytes
  frame : ∀ p, 432 ≤ (p - (aeadStack call.cpu).base).toNat →
    (mode = .seal → cipherCount call ≤ (p - targetAddr call).toNat) → s.mem.cells p = (savedFrame call.cpu).cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 13000000 in
theorem aead_start_mac {base mode} (call : AeadInvocation base mode)
    (ok : aeadGate mode call.text.bytes.size call.capacity = none) :
    ∃ out events block ciphertext, AeadReplay mode base call.cpu events out ∧ AuthStart call block ciphertext out ∧ AuthStartTrace call events := by
  have capacity := accepted_has_room call ok
  obtain ⟨s, first, original, prior, init, initTrace⟩ := aead_success_prefix call ok
  have key := key_block_bytes _ _ call.key call.nonce init.initialization.derived
  have state := init.initialization.accumulator
  cases mode
  · have atCipher : s.pc = routineAddress base .seal + 0x56#64 := by
      rw [init.initialization.pc, resume, callPC, BitVec.add_assoc]
      rfl
    obtain ⟨out, args, tail, ran, _, _, _, returned, saved, count, ptr, encrypted, frame, cipherArgsTrace, cipherTrace⟩ :=
      aead_run_cipher call prior atCipher init.initialization.arguments init.count (by intro h; contradiction) capacity
    let ciphertext := buffer out.mem (targetAddr call) (cipherCount call)
    have authPC : out.pc = routineAddress base .seal + 0x74#64 := by
      rw [returned, resume, callPC, BitVec.add_assoc]
      rfl
    have intact : AeadPolyState out.mem (aeadStatePtr call.cpu) (aeadKeyWords call.cpu original) 0 := by
      apply state.preserved
      intro i hi
      let p := aeadStatePtr call.cpu + BitVec.ofNat 64 i
      have off : 272 ≤ (p - (aeadStack call.cpu).base).toNat := by
        rw [show p = aeadStatePtr call.cpu + BitVec.ofNat 64 i from rfl, aead_state_address, BitVec.add_assoc, address_delta, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
        omega
      have owns : (aeadStack call.cpu).Contains p := by
        rw [show p = aeadStatePtr call.cpu + BitVec.ofNat 64 i from rfl, aead_state_address, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ call.stackExtent (336 + i) (by change 336 + i < 544; omega)
      apply frame p off (.inl (by rw [show p = aeadStatePtr call.cpu + BitVec.ofNat 64 i from rfl, aead_state_address, BitVec.add_assoc, address_delta, ← BitVec.ofNat_add, BitVec.toNat_ofNat]; omega))
      exact aead_cipher_output_distance call capacity p (fun h => call.stackOutput _ ⟨owns, h⟩)
    refine ⟨out, _, original, ciphertext, ran, ⟨⟨authPC, saved.stack⟩,
      ⟨saved, count.trans init.count, ptr, buffer_size _ _ _, rfl⟩, intact, key, fun _ => encrypted,
      fun h => by contradiction, ?_⟩, ?_⟩
    · intro p off disjoint
      exact (frame p (by omega) (.inr (by omega)) (disjoint rfl)).trans (init.frame p (by omega))
    · exact ⟨first, args ++ tail, List.append_assoc _ _ _, initTrace,
        ⟨args, tail, rfl, cipherArgsTrace, cipherTrace⟩⟩
  · have atRecord : s.pc = routineAddress base .openPacket + 0x60#64 := by
      rw [init.initialization.pc, resume, callPC, BitVec.add_assoc]
      rfl
    have data : DataGrants openCipherRecord s := by
      apply data_grants_of_events
      rw [open_record_accesses]
      intro a found
      obtain rfl := List.mem_singleton.mp found
      exact prior.text_offset_read call init.initialization.arguments
    obtain ⟨events, run, fragment⟩ := prior.fragment call open_record_checked atRecord data
    let out := execute openCipherRecord s
    obtain ⟨pc, mem, ptr⟩ := open_cipher_record_effect s
    have kept : ∀ r ∈ argumentRegisters, out.reg r = s.reg r := by
      have static : argumentRegisters.all (fun r => openCipherRecord.all (fun i => !(i.target == some r))) = true := by
        decide
      exact fun r h => execute_keeps_register _ _ _ (List.all_eq_true.mp static _ h)
    have saved := init.initialization.arguments.preserved kept
    have authPC : out.pc = routineAddress base .openPacket + 0x66#64 := by
      rw [pc, atRecord, BitVec.add_assoc]
      rfl
    have length : (sealedCiphertext call.text.bytes).size = cipherCount call := by
      rw [sealedCiphertext, ByteArray.size_extract, Nat.min_eq_left (Nat.sub_le ..), Nat.sub_zero]
      rfl
    refine ⟨out, _, original, sealedCiphertext call.text.bytes, run, ⟨⟨authPC, saved.stack⟩,
      ⟨saved, (execute_keeps_register _ _ _ (by decide)).trans init.count,
        ptr.trans (prior.text_source call init.initialization.arguments.text), length, run.cipher_bytes call⟩,
      ?_, key, fun h => by contradiction, fun _ => rfl, ?_⟩, ?_⟩
    · rw [mem]; exact state
    · intro p outside _
      rw [mem]
      exact init.frame p (by omega)
    · refine ⟨first, events, rfl, initTrace, FragmentTrace.of_replay fragment atRecord ?_⟩
      intro pair member
      obtain rfl := List.mem_singleton.mp member
      exact init.initialization.arguments.text

end Crypto.Poly1305.RISCV64
