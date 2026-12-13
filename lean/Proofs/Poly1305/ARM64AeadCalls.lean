import Proofs.Poly1305.ARM64AeadLinked
import Proofs.Poly1305.ARM64PolyCalls
import Proofs.Poly1305.ARM64MacTraceModel
import Proofs.ChaCha20.ARM64XorStandard

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.ARM64 (BlockEntry BlockResult blockPath block_replay block_serial block_path_permitted
  runBlock XorEntry XorResult XorLinkedEntry xor_whole_replay xor_serial xor_whole_allowed xor_reference xor_exterior
  runXor inputDisjoint memoryBuffer block_replay_abi xor_linked_abi xorBufferState xorWholePath
  xorOffset xor_buffer_input_abi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_call {base : Word} (id : CallId) (s : Arm64.State) (site : CallReady base id s)
    (kind : id.site.callee = .chaCha20) (entry : BlockEntry (id.enter s)) :
    let called := id.enter s
    let out := runBlock called
    ∃ events, AeadReplay base s events out ∧
      Crypto.ChaCha20.ARM64.Replay (LinkedRoutine.chaCha20.address base) called blockPath events.tail out ∧
      BlockResult called out ∧ out.pc = id.resume base ∧ out.sp = s.sp ∧
      events = callEvent base id s.sp :: events.tail := by
  let called := id.enter s
  obtain ⟨begin, pc, link, sp, mem⟩ := id.fetched s site.pc site.source site.live
  have image : (Crypto.ChaCha20.ARM64.program (LinkedRoutine.chaCha20.address base)).CodeLoaded called.mem := by
    rw [mem]
    change (LinkedRoutine.chaCha20.program base).CodeLoaded s.mem
    simpa only [kind] using site.target
  have start : called.pc = LinkedRoutine.chaCha20.address base := by rwa [kind] at pc
  obtain ⟨events, proof⟩ := block_replay called entry start image
  have allowed := Crypto.ChaCha20.ARM64.permitted_list_is_local _ block_path_permitted
  have facts := block_serial called entry
  refine ⟨_, AeadReplay.append (.poly begin) (.cipher proof allowed (block_replay_abi proof facts)), proof, facts,
    facts.returns.trans link, facts.stack.trans sp, ?_⟩
  change instructionObservation (.bl id.site.displacement) s :: events = _
  change InstructionObservation.mk s.pc called.pc s.sp called.sp [] :: events = _
  rw [site.pc, pc, sp]
  rfl

theorem xor_address (base : Word) :
    LinkedRoutine.chaCha20Xor.address base =
      LinkedRoutine.chaCha20.address base + BitVec.ofNat 64 Crypto.ChaCha20.ARM64.xorOffset := by
  unfold LinkedRoutine.address
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

structure CipherEffect (s out : Arm64.State) : Prop where
  reference : Crypto.Reference.chacha20Xor (readBytes s.mem (s.readReg64 .x0) 32)
      (UInt32.ofBitVec (s.readReg32 .x2)) (readBytes s.mem (s.readReg64 .x1) 12)
      (memoryBuffer s.mem (s.readReg64 .x3) (s.readReg64 .x5).toNat) =
    .ok (memoryBuffer out.mem (s.readReg64 .x4) (s.readReg64 .x5).toNat)
  frame : ∀ p, 208 ≤ (p - (s.sp - 208#64)).toNat →
    (s.readReg64 .x5).toNat ≤ (p - s.readReg64 .x4).toNat → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem cipher_call {base : Word} (id : CallId) (s : Arm64.State) (site : CallReady base id s)
    (kind : id.site.callee = .chaCha20Xor)
    (loaded : (LinkedRoutine.chaCha20.program base).CodeLoaded s.mem)
    (entry : XorLinkedEntry (id.enter s))
    (keyAway : inputDisjoint (xorBufferState (id.enter s)) ((xorBufferState (id.enter s)).readReg64 .x0) 32)
    (nonceAway : inputDisjoint (xorBufferState (id.enter s)) ((xorBufferState (id.enter s)).readReg64 .x1) 12)
    (sourceAway : inputDisjoint (xorBufferState (id.enter s)) ((xorBufferState (id.enter s)).readReg64 .x3) ((xorBufferState (id.enter s)).readReg64 .x5).toNat) :
    let called := id.enter s
    let inside := xorBufferState called
    let out := runXor inside
    ∃ events, AeadReplay base s events out ∧
      Crypto.ChaCha20.ARM64.Replay (LinkedRoutine.chaCha20.address base) called (xorWholePath called) events.tail out ∧
      CipherEffect inside out ∧ XorResult inside out ∧ out.pc = id.resume base ∧ out.sp = s.sp ∧
      events = callEvent base id s.sp :: events.tail := by
  let called := id.enter s
  let inside := xorBufferState called
  obtain ⟨begin, pc, link, sp, mem⟩ := id.fetched s site.pc site.source site.live
  have image : (Crypto.ChaCha20.ARM64.program (LinkedRoutine.chaCha20.address base)).CodeLoaded called.mem := by
    rw [mem]
    exact loaded
  have start : called.pc = LinkedRoutine.chaCha20.address base + BitVec.ofNat 64 Crypto.ChaCha20.ARM64.xorOffset := by
    rwa [kind, xor_address] at pc
  obtain ⟨events, proof⟩ := xor_whole_replay called start image entry
  have facts := xor_serial inside entry.body
  have abi := xor_linked_abi proof facts (xor_buffer_input_abi called)
  have valid := xor_whole_allowed called
  have linkKept : inside.readReg64 .lr = called.readReg64 .lr := by
    simp (config := {decide := true}) [inside, xorBufferState, Arm64.State.readReg64,
      Arm64.State.writeReg32, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  refine ⟨_, AeadReplay.append (.poly begin) (.cipher proof valid abi), proof,
    ⟨xor_reference inside entry.body keyAway nonceAway sourceAway, ?_⟩, facts,
    facts.returns.trans (linkKept.trans link), facts.stack.trans sp, ?_⟩
  swap
  · change instructionObservation (.bl id.site.displacement) s :: events = _
    change InstructionObservation.mk s.pc called.pc s.sp called.sp [] :: events = _
    rw [site.pc, pc, sp]
    rfl
  intro p outsideStack outsideOutput
  apply xor_exterior inside entry.body p outsideStack
  have setup := Crypto.ChaCha20.ARM64.setup_values inside
  have count := congrArg BitVec.toNat setup.2.2.2.2.2.2
  change Crypto.ChaCha20.ARM64.remainingBytes (Crypto.ChaCha20.ARM64.streamSetup inside) = _ at count
  rw [count, setup.2.2.2.2.2.1]
  exact outsideOutput

end Crypto.Poly1305.ARM64
