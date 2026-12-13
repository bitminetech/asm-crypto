import Proofs.Poly1305.RISCV64AeadStartMac
import Proofs.Poly1305.RISCV64AeadTagLoop

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline Crypto.Reference
open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.ChaCha20 (atByte readBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write
  caller_outside_delta read8_of_cell address_delta)
open Crypto.HMACSHA256 (copy_offset_distance)
open EthLib.Cryptography.ChaCha20Poly1305 (Tag poly1305 poly1305Key macData)

def expectedTag {base mode} (call : AeadInvocation base mode) (ciphertext : ByteArray) : Tag :=
  poly1305 (poly1305Key call.key call.nonce) (macData call.aad.bytes ciphertext)

def tagPayload {base mode} (call : AeadInvocation base mode) : Word :=
  ciphertextAddress call + BitVec.ofNat 64 (cipherCount call)

def tagStartOffset : AeadMode → Nat
  | .seal => 0xc0
  | .openPacket => 0xb2

structure TagReady {base mode} (call : AeadInvocation base mode) (ciphertext : ByteArray) (s : CPU) : Prop where
  pc : s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (tagStartOffset mode)
  inputs : AuthenticationInputs call ciphertext s
  tag : readBytes s.mem (aeadTagAddress call.cpu) 16 = expectedTag call ciphertext
  encrypted : mode = .seal → chacha20Xor call.key 1 call.nonce call.text.bytes = .ok ciphertext
  opening : mode = .openPacket → ciphertext = sealedCiphertext call.text.bytes
  frame : ∀ p, 432 ≤ (p - (aeadStack call.cpu).base).toNat →
    (mode = .seal → cipherCount call ≤ (p - targetAddr call).toNat) →
    s.mem.cells p = (savedFrame call.cpu).cells p

structure AeadTagTrace {base mode} (call : AeadInvocation base mode) (events : List (List Access)) : Prop where
  parts : ∃ first absorb args emit, events = absorb ++ args ++ emit ∧
    AuthStartTrace call first ∧ AuthenticationTrace call first absorb ∧
    FragmentTrace aeadEmitArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (emitArgsOffset mode)) [] args ∧
    LeafCallTrace emitProgram base (emitLabel mode) .emit
      [(2#5, aeadWorkspace call.cpu), (10#5, aeadStatePtr call.cpu), (11#5, aeadTagAddress call.cpu)] emit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem aead_make_tag {base mode} (call : AeadInvocation base mode)
    (ok : aeadGate mode call.text.bytes.size call.capacity = none) :
    ∃ out events ciphertext, AeadReplay mode base call.cpu events out ∧ TagReady call ciphertext out ∧ AeadTagTrace call events := by
  have capacity := accepted_has_room call ok
  obtain ⟨s, first, block, ciphertext, initial, ready, firstTrace⟩ := aead_start_mac call ok
  obtain ⟨t, middle, absorb, inputs, pc, poly, frame, authTrace⟩ :=
    aead_authenticate_data call initial ready.ready ready.inputs capacity ready.state
  obtain ⟨out, args, tail, replay, _, returned, _, stack, tag, keep, held, argsTrace, leafTrace⟩ :=
    aead_emit_tag call absorb block ciphertext ready.derived pc inputs.arguments.stack poly
  have exterior (p : Word) (outside : 432 ≤ (p - (aeadStack call.cpu).base).toNat) :
      out.mem.cells p = t.mem.cells p := by
    apply keep
    rw [tag_address_offset, copy_offset_distance _ _ 416 (by omega)]
    omega
  have same : messageAt out.mem (ciphertextAddress call) (cipherCount call) =
      messageAt t.mem (ciphertextAddress call) (cipherCount call) := by
    apply messageAt_congr
    intro i hi
    apply read8_of_cell
    apply exterior
    have disjoint : ¬(aeadStack call.cpu).Contains (ciphertextAddress call + BitVec.ofNat 64 i) := by
      intro h
      cases mode
      · exact call.stackOutput _ ⟨h, call.target_contains capacity i hi⟩
      · exact call.stackInputs _ (by simp [aeadInputs]) _ ⟨h, call.source_contains i hi⟩
    exact (by decide : 432 ≤ 544).trans (caller_outside_delta _ call.stackExtent _ disjoint)
  refine ⟨out, _, ciphertext, replay, ⟨?_, inputs.preserved held same, tag, ready.encrypted, ready.opening, ?_⟩,
    ⟨first, middle, args, tail, rfl, firstTrace, authTrace, argsTrace, leafTrace⟩⟩
  · rw [returned.returns, resume, callPC, BitVec.add_assoc]
    cases mode <;> rfl
  · intro p outside away
    exact (exterior p outside).trans ((frame p outside).trans (ready.frame p outside away))

theorem tag_region_read {base mode s first} (call : AeadInvocation base mode)
    (run : AeadReplay mode base call.cpu first s) (i w : Nat) (inside : i + w ≤ 16) :
    s.mem.canRead (atByte (aeadTagAddress call.cpu) i) w = true := by
  rw [atByte, tag_address_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (run.memory_grants _ _).2 (call.stack_canRead (416 + i) w (by omega))

theorem aead_output_write {base mode s first} (call : AeadInvocation base mode)
    (run : AeadReplay mode base call.cpu first s) (i w : Nat) (inside : i + w ≤ call.capacity) :
    s.mem.canWrite ((aeadOutput call.cpu call.capacity).base + BitVec.ofNat 64 i) w = true := by
  rw [(run.memory_grants _ _).1]
  exact caller_region_write _ _ call.outputExtent call.outputWrite i w inside

private theorem tag_match_bytes (m : Arm64.Memory) (a b : Word) :
    tagMatchPrefix m a b 16 ↔ readBytes m a 16 = readBytes m b 16 := by
  constructor
  · intro same
    apply Vector.ext
    intro i hi
    simp only [readBytes, Vector.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (same i hi)
  · intro same i hi
    have eq := congrArg (fun v : Vector UInt8 16 => v[i]'hi) same
    simp only [readBytes, Vector.getElem_ofFn] at eq
    exact UInt8.toBitVec_inj.mpr eq

theorem aead_input_tag {base s first} (call : AeadInvocation base .openPacket)
    (run : AeadReplay .openPacket base call.cpu first s) (has : 16 ≤ call.text.bytes.size) :
    readBytes s.mem (tagPayload call) 16 = sealedTag call.text.bytes := by
  apply Vector.ext
  intro i hi
  simp only [readBytes, Vector.getElem_ofFn, sealedTag]
  have inside : cipherCount call + i < call.text.bytes.size := by
    change call.text.bytes.size - 16 + i < call.text.bytes.size
    omega
  have lane := (run.text_encoding call).bytes ⟨cipherCount call + i, inside⟩
  change s.mem.read8 ((aeadText call.cpu call.text).base + BitVec.ofNat 64 (call.text.offset + (cipherCount call + i))) =
    (call.text.bytes[cipherCount call + i]!).toBitVec at lane
  apply UInt8.toBitVec_inj.mp
  unfold tagPayload ciphertextAddress sourceAddr aeadPayload
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  exact lane

private theorem supplied_tag_read {base s first} (call : AeadInvocation base .openPacket)
    (run : AeadReplay .openPacket base call.cpu first s) (has : 16 ≤ call.text.bytes.size)
    (i w : Nat) (inside : i + w ≤ 16) :
    s.mem.canRead (atByte (tagPayload call) i) w = true := by
  let r := aeadPayload (aeadText call.cpu call.text).base call.text
  have extent := call.extent (aeadText call.cpu call.text) (by simp [aeadInputs])
  obtain ⟨_, _, lo, hi⟩ := call.textLayout
  change (aeadText call.cpu call.text).base.toNat + call.text.size ≤ 2 ^ 64 at extent
  have fits : r.Valid := by
    change ((aeadText call.cpu call.text).base + BitVec.ofNat 64 call.text.offset).toNat + call.text.bytes.size ≤ 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : call.text.offset < 2 ^ 64)]
    have wraps := Nat.mod_le ((aeadText call.cpu call.text).base.toNat + call.text.offset) (2 ^ 64)
    omega
  have available : cipherCount call + i + w ≤ r.bytes := by
    change call.text.bytes.size - 16 + i + w ≤ call.text.bytes.size
    omega
  change s.mem.canRead ((r.base + BitVec.ofNat 64 (cipherCount call)) + BitVec.ofNat 64 i) w = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (run.memory_grants _ _).2
    (caller_region_read _ _ fits (call.inputRead r (by simp [r, aeadReads, aeadText])) _ _ available)

private theorem tag_registered (ops : List Op) (s : CPU)
    (checked : heldRegisters.all (fun r => ops.all (fun i => !(i.target == some r))) = true) :
    ∀ r ∈ heldRegisters, (execute ops s).reg r = s.reg r :=
  fun r member => execute_keeps_register _ _ _ (List.all_eq_true.mp checked _ member)

structure VerifyTrace {base} (call : AeadInvocation base .openPacket) (events : List (List Access)) : Prop where
  parts : ∃ start branch, events = start ++
      tagLoopObservations (openTagObservations (routineAddress base .openPacket + 0xba#64)
        (aeadTagAddress call.cpu) (tagPayload call)) 0 16 ++ branch ∧
    FragmentTrace openTagStart (routineAddress base .openPacket + 0xb2#64) [] start ∧
    TerminalTrace openTagBranch.dropLast (scalar (.branch .ne 30#5 0#5 40#64) 4)
      (routineAddress base .openPacket + 0xda#64) [] branch ∧
    ∃ entry : CPU, branch = observations openTagBranch entry ∧
      entry.pc = routineAddress base .openPacket + 0xda#64 ∧
      (execute openTagBranch entry).pc = routineAddress base .openPacket +
        (if expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes then 0xe0#64 else 0x104#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 13000000 in
theorem aead_verify_tag {base s first ciphertext} (call : AeadInvocation base .openPacket)
    (prior : AeadReplay .openPacket base call.cpu first s) (ready : TagReady call ciphertext s)
    (ok : aeadGate .openPacket call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay .openPacket base call.cpu (first ++ events) out ∧
      out.pc = routineAddress base .openPacket +
        (if expectedTag call ciphertext = sealedTag call.text.bytes then 0xe0#64 else 0x104#64) ∧
      out.reg 10#5 = 6#64 ∧ out.mem = s.mem ∧ AuthenticationInputs call ciphertext out ∧ VerifyTrace call events := by
  let staged := execute openTagStart s
  have startImage : checkFragment decryptInstructions 0xb2 openTagStart = true := by decide +kernel
  have data : DataGrants openTagStart s := by repeat' first | exact True.intro | exact rfl | constructor
  obtain ⟨start, ran, headReplay⟩ := prior.fragment call startImage ready.pc data
  obtain ⟨pc, mem, ptr, zero, acc⟩ := open_tag_start_effect s
  change staged.pc = _ at pc
  change staged.mem = _ at mem
  change staged.reg 6#5 = _ at ptr
  change staged.reg 7#5 = _ at zero
  change staged.reg 30#5 = _ at acc
  have held := tag_registered openTagStart s (by decide)
  have stack := (held 2#5 (by decide)).trans ready.inputs.arguments.stack
  have pointer : staged.reg 6#5 = tagPayload call := by rw [ptr, ready.inputs.pointer, ready.inputs.count, tagPayload]
  have startPC : staged.pc = routineAddress base .openPacket + 0xba#64 := by
    rw [pc, ready.pc, BitVec.add_assoc]
    rfl
  have has := accepted_has_tag ok rfl
  have reads (i : Nat) (hi : i < 16) :
      staged.mem.canRead (atByte (staged.reg 2#5 + 144#64) i) 1 = true ∧
        staged.mem.canRead (atByte (staged.reg 6#5) i) 1 = true := by
    rw [stack, ← aeadTagAddress, pointer]
    exact ⟨tag_region_read call ran i 1 (by omega), supplied_tag_read call ran has i 1 (by omega)⟩
  have empty : staged.reg 30#5 = 0#64 ↔ tagMatchPrefix staged.mem (staged.reg 2#5 + 144#64) (staged.reg 6#5) 0 := by
    simp [acc, tagMatchPrefix]
  obtain ⟨v, middle, compared, _, comparePC, compareMem, _, _, matched, regs, tagTrace⟩ :=
    aead_compare_tag call ran (n := 0) (by decide) startPC zero empty reads
  rw [tag_match_bytes, stack, ← aeadTagAddress, pointer, mem, ready.tag, aead_input_tag call prior has] at matched
  have branchImage : checkFragment decryptInstructions 0xda openTagBranch = true := by decide +kernel
  have noData : DataGrants openTagBranch v := by repeat' first | exact True.intro | exact rfl | constructor
  obtain ⟨tail, replay, branchReplay⟩ := compared.fragment call branchImage comparePC noData
  let out := execute openTagBranch v
  obtain ⟨branch, memory, status⟩ := open_tag_branch_effect v
  have unchanged : out.mem = s.mem := memory.trans (compareMem.trans mem)
  have outPC : out.pc = routineAddress base .openPacket +
      (if expectedTag call ciphertext = sealedTag call.text.bytes then 0xe0#64 else 0x104#64) := by
    change (execute openTagBranch v).pc = _
    rw [branch, comparePC]
    split
    · rename_i yes
      rw [if_pos (matched.mp yes), BitVec.add_assoc]
      rfl
    · rename_i no
      rw [if_neg (fun h => no (matched.mpr h)), BitVec.add_assoc]
      rfl
  refine ⟨out, start ++ middle ++ tail, by simpa only [List.append_assoc] using replay, outPC, status, unchanged,
    ready.inputs.preserved ?_ (congrArg (fun m => messageAt m (ciphertextAddress call) (cipherCount call)) unchanged), ?_⟩
  · intro r member
    exact ((tag_registered openTagBranch v (by decide) r member).trans (regs r member)).trans (held r member)
  · refine ⟨start, tail, ?_, FragmentTrace.of_replay headReplay ready.pc (by simp),
      TerminalTrace.of_replay branchReplay comparePC (by simp), v, branchReplay.observations_eq, comparePC, ?_⟩
    · rw [tagTrace, startPC, stack, pointer]
      rfl
    · exact (ready.opening rfl) ▸ outPC

end Crypto.Poly1305.RISCV64
