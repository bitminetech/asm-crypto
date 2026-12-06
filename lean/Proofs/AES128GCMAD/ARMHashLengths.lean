import Proofs.AES128GCMAD.ARMHashCiphertext
import Proofs.AES128GCMAE.ARMLengthEncoding
import Proofs.AES128GCMAE.ARMLengths

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read read8_of_cell caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList stackRegion)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase callStack aadBuffer Readable hashLengths lengthsBase lengthWords
  lengths_arguments length_bits stored_lengths HashData blockAt limbs_block_value)
open Crypto.Reference (gcmLengths gcmEncryptedPayload gcmBlockValue)
open AES128GHASH (ethUpdate)
open AES128GHASH.ARM64 (inputRegion count limbsAt)

def lengthPayload {base : Addr} (call : Invocation base) : ByteArray :=
  ⟨(gcmLengths call.associated.bytes.size (call.sealed.bytes.size - 16)).toArray⟩

theorem length_payload_size {base : Addr} (call : Invocation base) : (lengthPayload call).size = 16 :=
  Vector.size_toArray (gcmLengths call.associated.bytes.size (call.sealed.bytes.size - 16))

theorem length_update {base : Addr} (call : Invocation base) (y h : AES128GHASH.Block) :
    ethUpdate y h (lengthPayload call) = AES128GHASH.mul
      (y ^^^ gcmBlockValue (gcmLengths call.associated.bytes.size (call.sealed.bytes.size - 16))) h := by
  unfold ethUpdate
  rw [length_payload_size]
  change AES128GHASH.mul (y ^^^ AES128GHASH.ethPaddedBlock (lengthPayload call) 0) h = _
  congr 1

private theorem aad_after_hash {base : Addr} (call : Invocation base) {s : State} {value : AES128GHASH.Block}
    (initial : HashPrefix call s value) : EncodedByteList s.mem (aadBuffer call.cpu call.aadExtent).base call.associated := by
  apply call.aadEncoding.preserved call.aadLayout call.aadSize call.aadAccess.valid
  intro p hit
  exact initial.frame p (fun stack => call.separate p (.inl stack) (.inr (.inr (.inr (.inl hit)))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem authenticate_lengths {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    {value : AES128GHASH.Block} (start : LinkedExecution (imageAt base) call.cpu prior s)
    (initial : HashPrefix call s value) (pc : s.pc = base + 0xf4#64) :
    ∃ obs out, LinkedExecution (imageAt base) s obs out ∧ out.pc = base + 0x128#64 ∧
      HashPrefix call out (ethUpdate value (hashKeyValue call) (lengthPayload call)) ∧ HashPhaseTrace call .lengths obs := by
  let ready := runDecoded hashLengths s
  have aadRead : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true := by
    rw [initial.work.aad]
    have enough : 24 ≤ call.aadExtent := by
      have := call.aadLayout.1
      have := call.aadLayout.2.2.1
      have := call.aadSize
      omega
    exact caller_region_read s.mem _ call.aadAccess.valid (fun p hit => read_of_run start (call.aadAccess.bytes p hit)) 16 8 enough
  have writeLow : s.mem.canWrite (lengthsBase s) 8 = true := workspace_write call start initial.stack 784 8 (by decide)
  have writeHigh : s.mem.canWrite (lengthsBase s + 8#64) 8 = true := by
    rw [lengthsBase, BitVec.add_assoc]
    exact workspace_write call start initial.stack 792 8 (by decide)
  obtain ⟨y, h, source, length, mem, stack, running, cursor⟩ := lengths_arguments s aadRead writeLow writeHigh
  change ready.mem = lengthWords s at mem
  have atHash : ready.pc = base + BitVec.ofNat 64 HashSite.lengths.call.offset := by rw [cursor, pc, BitVec.add_assoc]; rfl
  have active : ready.status = .Running := running.trans initial.live
  obtain ⟨front, frontReplay, placed⟩ := wrapper_fragment fragment_layout.2.2.2.2.2.2.2.1 pc (call.images.kept start) active
  have history := start.append placed
  have address : ready.readReg64 .x2 = workspaceBase call.cpu + 784#64 := source.trans (congrArg (· + 784#64) initial.stack)
  have countWord : count ready = 16#64 := length
  have region : inputRegion ready = ⟨workspaceBase call.cpu + BitVec.ofNat 64 784, 16⟩ := by
    unfold inputRegion
    rw [address, countWord]
    rfl
  have access : Readable ready.mem (inputRegion ready) := by
    rw [region]
    exact ⟨slot_valid call 784 16 (by decide), fun p hit =>
      read_of_run history (call.stackAccess.bytes p (slot_inside call 784 16 (by decide) p hit))⟩
  have apart : (stackRegion (workspaceBase call.cpu) 16).Disjoint (inputRegion ready) := by
    rw [region]
    exact child_slot_disjoint call 16 784 16 (by decide) (by decide)
  have window : HashWindow call .lengths ready :=
    ⟨atHash, active, stack.trans initial.stack, y.trans (congrArg (· + 768#64) initial.stack),
      h.trans (congrArg (· + 704#64) initial.stack), access, apart⟩
  have countAad : s.mem.read64 (call.cpu.readReg64 .x3 + 16#64) = BitVec.ofNat 64 call.associated.bytes.size :=
    (aad_after_hash call initial).count
  have aadBits : s.mem.read64 (s.readReg64 .x22 + 16#64) <<< 3 = BitVec.ofNat 64 (8 * call.associated.bytes.size) := by
    rw [initial.work.aad, countAad, length_bits]
  have cipherBits : s.readReg64 .x24 <<< 3 = BitVec.ofNat 64 (8 * (call.sealed.bytes.size - 16)) := by
    have size := congrArg (BitVec.ofNat 64) initial.work.count
    have word : s.readReg64 .x24 = BitVec.ofNat 64 (call.sealed.bytes.size - 16) := by simpa using size
    rw [word, length_bits]
  have encoded : blockAt ready.mem (workspaceBase call.cpu + 784#64) =
      gcmLengths call.associated.bytes.size (call.sealed.bytes.size - 16) := by
    rw [mem]
    unfold lengthWords lengthsBase
    rw [initial.stack, aadBits, cipherBits]
    exact stored_lengths s.mem _ _ _
  have data : HashData ready (lengthPayload call) := by
    refine ⟨by simp only [countWord, length_payload_size]; rfl, ?_⟩
    intro i within
    rw [address]
    have fits : i < 16 := by simpa only [length_payload_size] using within
    have byte := congrArg (fun v : Vector UInt8 16 => v[i]'fits) encoded
    simp only [blockAt, Vector.getElem_ofFn] at byte
    exact (UInt8.toBitVec_ofBitVec _).symm.trans (congrArg UInt8.toBitVec byte)
  have changedOnly (p : Addr) (outside : ¬(⟨workspaceBase call.cpu + 784#64, 16⟩ : Region).Contains p) :
      ready.mem.cells p = s.mem.cells p := by
    simp only [mem, lengthWords, lengthsBase, initial.stack, BitVec.add_assoc, BitVec.reduceAdd]
    have write (m : Arm64.Memory) (off : Nat) (w : Addr) (lower : 784 ≤ off) (upper : off + 8 ≤ 800) :
        (m.write64 (workspaceBase call.cpu + BitVec.ofNat 64 off) w).cells p = m.cells p :=
      workspace_store_frame call 784 16 off .X64 lower upper (by decide) p outside m w
    rw [write _ 792 _ (by decide) (by decide), write _ 784 _ (by decide) (by decide)]
  have keepBlock (off : Nat) (beforeLengths : off + 16 ≤ 784) :
      blockAt ready.mem (workspaceBase call.cpu + BitVec.ofNat 64 off) =
        blockAt s.mem (workspaceBase call.cpu + BitVec.ofNat 64 off) := by
    apply Vector.ext
    intro i fit
    simp only [blockAt, Vector.getElem_ofFn]
    congr 1
    let p := workspaceBase call.cpu + BitVec.ofNat 64 off + BitVec.ofNat 64 i
    have here := caller_region_contains_offset _ (slot_valid call off 16 (by omega)) _ fit
    exact read8_of_cell p (changedOnly p (fun hit => slot_disjoint call off 16 784 16 beforeLengths (by decide) p ⟨here, hit⟩))
  have material : HashPrefix call ready value := by
    refine ⟨active, window.stack, initial.work.frame (decoded_register_frame _ _ _ (by decide +kernel)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((decoded_register_frame (fun i => i == 25) hashLengths s (by decide +kernel)).regs 25#5 (by decide)).trans initial.cursor
    · rw [limbs_block_value, keepBlock 768 (by decide), ← limbs_block_value]; exact initial.accumulator
    · rw [limbs_block_value, keepBlock 704 (by decide), ← limbs_block_value]; exact initial.key
    · exact (keepBlock 720 (by decide)).trans initial.mask
    · apply initial.decipher.keep
      intro p inside
      rcases inside with schedule | counter
      · exact changedOnly p (fun hit => slot_disjoint call 0 704 784 16 (by decide) (by decide) p ⟨schedule, hit⟩)
      · exact changedOnly p (fun hit => slot_disjoint call 784 16 800 16 (by decide) (by decide) p ⟨hit, counter⟩)
    · intro p outside
      exact (changedOnly p (fun hit => outside (working_slot_inside call 784 16 (by decide) p hit))).trans (initial.localFrame p outside)
  obtain ⟨body, out, hashed, returned, bounded, trace⟩ := update_hash call .lengths history window (lengthPayload call) data
  have observed : front ++ body = hashSetupEvents call .lengths ++ body := by
    rw [frontReplay.decoded_events, Crypto.AES128GCMAE.ARM64.hash_lengths_setup_trace s aadRead writeLow writeHigh,
      pc, initial.stack, initial.work.aad]
    rfl
  refine ⟨front ++ body, out, placed.append hashed, ?_, material.updated returned,
    ⟨ready, out, body, observed, trace, window, address, by rw [countWord]; rfl,
      by simpa only [length_payload_size] using bounded⟩⟩
  rw [returned.returns, atHash, BitVec.add_assoc]
  rfl

end Crypto.AES128GCMAD.ARM64
