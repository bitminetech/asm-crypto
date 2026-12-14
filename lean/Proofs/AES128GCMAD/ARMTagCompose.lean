import Proofs.AES128GCMAD.ARMHashLengths
import Proofs.AES128GCMAD.ARMTagReference

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation runDecoded addWithCarry64_add instructionObservation dataAccesses)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (stepEvents nextEvent traceReads)
open Crypto.AES128GCMAE.ARM64 (Addr addOffset writeResult workspaceBase limbs_block_value entryCapacity)
open Crypto.Reference (gcmBlockValue gcmEncryptedPayload gcmEncryptedPayload_size gcmTag gcmJ0 gcmLengths aes128Expand)
open EthLib.Base.ByteOrder (ofBE_toBE toBE)
open AES128GHASH (ethUpdate)
open AES128GHASH.ARM64 (limbsAt)

structure TagMaterial (s : State) : Prop where
  accumulatorLow : s.mem.canRead (s.sp + 768#64) 8 = true
  accumulatorHigh : s.mem.canRead (s.sp + 776#64) 8 = true
  maskLow : s.mem.canRead (s.sp + 720#64) 8 = true
  maskHigh : s.mem.canRead (s.sp + 728#64) 8 = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem combine_tag_effect (s : State) (access : TagMaterial s) :
    let out := runDecoded combineTag s
    out.readReg64 .x9 = s.mem.read64 (s.sp + 768#64) ^^^ s.mem.read64 (s.sp + 720#64) ∧
      out.readReg64 .x10 = s.mem.read64 (s.sp + 776#64) ^^^ s.mem.read64 (s.sp + 728#64) ∧
      out.mem = s.mem ∧ out.pc = s.pc + 24#64 ∧ out.status = s.status ∧ out.sp = s.sp := by
  obtain ⟨lo, hi, maskLo, maskHi⟩ := access
  simp (config := {decide := true}) [combineTag, writeResult, addOffset, runDecoded, execInstWithSvc,
    execAddSubImm, execLdp, evalAddSub, evalLogical, addWithCarry64_add, State.readReg, State.writeReg,
    shiftVal, shift64, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
    Reg.x9, Reg.x10, Reg.x11, Reg.x12, lo, hi, maskLo, maskHi, BitVec.add_assoc]

def combineTagEvents (pc sp : Addr) : List InstructionObservation :=
  stepEvents pc sp [[], traceReads sp [768#64, 776#64], [], traceReads sp [720#64, 728#64], [], []]

set_option maxRecDepth 10500 in
set_option maxHeartbeats 4200000 in
theorem combine_tag_trace (s : State) (access : TagMaterial s) : decodedEvents combineTag s = combineTagEvents s.pc s.sp := by
  obtain ⟨lo, hi, maskLo, maskHi⟩ := access
  simp (config := {decide := true}) [combineTag, writeResult, combineTagEvents, addOffset, decodedEvents, stepEvents,
    nextEvent, traceReads, instructionObservation, dataAccesses, execInstWithSvc, execAddSubImm, execLdp, evalAddSub,
    evalLogical, addWithCarry64_add, State.readReg, State.writeReg, shiftVal, shift64, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, MemWidth.bytes,
    Reg.x9, Reg.x10, Reg.x11, Reg.x12, lo, hi, maskLo, maskHi, BitVec.add_assoc]

def authValue {base : Addr} (call : Invocation base) : AES128GHASH.Block :=
  let key := hashKeyValue call
  let associated := ethUpdate 0 key call.associated.bytes
  let ciphertext := ethUpdate associated key (gcmEncryptedPayload call.sealed.bytes)
  AES128GHASH.mul (ciphertext ^^^ gcmBlockValue (gcmLengths call.associated.bytes.size (call.sealed.bytes.size - 16))) key

structure AuthenticatedBodyTrace {base : Addr} (call : Invocation base) (events : List InstructionObservation) : Prop where
  phases : ∃ opening associated ciphertext lengths,
    OpeningSetupTrace call opening ∧ HashPhaseTrace call .associated associated ∧
    HashPhaseTrace call .ciphertext ciphertext ∧ HashPhaseTrace call .lengths lengths ∧
    events = (((opening ++ associated) ++ ciphertext) ++ lengths)

set_option maxRecDepth 11000 in
theorem authenticated_state {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (entryCapacity call.cpu).toNat) :
    ∃ obs out, LinkedExecution (imageAt base) call.cpu obs out ∧ out.pc = base + 0x128#64 ∧
      HashPrefix call out (authValue call) ∧ AuthenticatedBodyTrace call obs := by
  obtain ⟨openingEvents, setup, path, initial, openingTrace⟩ := opening_prefix call hasTag room
  obtain ⟨aadEvents, _, associated, next, aad, aadTrace⟩ := authenticate_associated call path initial
  have throughAad := path.append associated
  obtain ⟨cipherEvents, _, ciphertext, next, sealed, cipherTrace⟩ := authenticate_ciphertext call throughAad aad next
  have throughCiphertext := throughAad.append ciphertext
  obtain ⟨lengthEvents, out, lengths, atCompare, material, lengthTrace⟩ := authenticate_lengths call throughCiphertext sealed next
  rw [length_update] at material
  exact ⟨_, out, throughCiphertext.append lengths, atCompare, material,
    ⟨openingEvents, aadEvents, cipherEvents, lengthEvents, openingTrace, aadTrace, cipherTrace, lengthTrace, rfl⟩⟩

private theorem block_value_encode (value : AES128GHASH.Block) : gcmBlockValue (toBE 16 value.toNat) = value := by
  unfold gcmBlockValue
  rw [ofBE_toBE, Nat.mod_eq_of_lt value.isLt]
  simp

private theorem rev_xor (a b : BitVec 64) : rev64 (a ^^^ b) = rev64 a ^^^ rev64 b := by
  simp only [rev64, BitVec.extractLsb'_xor, ← BitVec.xor_append]

theorem combine_tag_reference {base : Addr} (call : Invocation base) {s : State} (auth : HashPrefix call s (authValue call))
    (access : TagMaterial s) :
    let out := runDecoded combineTag s
    @Eq (BitVec 128) (rev64 (out.readReg64 .x9) ++ rev64 (out.readReg64 .x10))
      (gcmBlockValue (gcmTag (aes128Expand call.key) call.iv call.associated.bytes (gcmEncryptedPayload call.sealed.bytes))) := by
  obtain ⟨first, second, _, _, _, _⟩ := combine_tag_effect s access
  dsimp only
  rw [first, second, auth.stack, rev_xor, rev_xor, ← BitVec.xor_append]
  have shape : @Eq (BitVec 128)
      ((rev64 (s.mem.read64 (workspaceBase call.cpu + 768#64)) ++ rev64 (s.mem.read64 (workspaceBase call.cpu + 776#64))) ^^^
        (rev64 (s.mem.read64 (workspaceBase call.cpu + 720#64)) ++ rev64 (s.mem.read64 (workspaceBase call.cpu + 728#64))))
      ((limbsAt s.mem (workspaceBase call.cpu + 768#64)).pack ^^^
        (limbsAt s.mem (workspaceBase call.cpu + 720#64)).pack) := by
    simp [limbsAt, AES128GHASH.Limbs.pack, BitVec.add_assoc]
  rw [shape, auth.accumulator, limbs_block_value, auth.mask]
  simp only [gcmTag, block_value_encode, authValue, hashKeyValue, maskValue, gcmEncryptedPayload_size]

end Crypto.AES128GCMAD.ARM64
