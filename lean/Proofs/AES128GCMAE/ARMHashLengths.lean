import Proofs.AES128GCMAE.ARMHashCiphertext
import Proofs.AES128GCMAE.ARMLengthEncoding
import Proofs.AES128GCMAE.ARMLengths

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Reference (gcmLengths)
open Crypto.HMACSHA256 (stackRegion)
open AES128GHASH.ARM64 (inputRegion count)

structure LengthsReady {base : Addr} (call : Invocation base) (before out : State) : Prop where
  window : HashWindow call out
  data : HashData out (lengthPayload call)
  work : WorkRegisters call.cpu out
  pc : out.pc = base + 0x134#64
  source : out.readReg64 .x2 = workspaceBase call.cpu + 784#64
  count : (AES128GHASH.ARM64.count out).toNat = 16
  frame : ∀ p, ¬(⟨workspaceBase call.cpu + 784#64, 16⟩ : Region).Contains p →
    out.mem.cells p = before.mem.cells p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3400000 in
theorem place_hash_lengths {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu prior s) (atSetup : s.pc = base + 0x104#64)
    (stack : s.sp = workspaceBase call.cpu) (live : s.status = .Running) (args : WorkRegisters call.cpu s) :
    let out := runDecoded hashLengths s
    ∃ obs, LinkedExecution (imageAt base) s obs out ∧ LengthsReady call s out ∧ obs.length ≤ 12 ∧
      obs = hashLengthEvents (base + 0x104#64) (workspaceBase call.cpu) (call.cpu.readReg64 .x3) := by
  let out := runDecoded hashLengths s
  have associatedRead : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true := by
    rw [args.associated]
    exact aad_word_read call start 16 (by decide)
  have writeLow : s.mem.canWrite (lengthsBase s) 8 = true := workspace_write call start stack 784 8 (by decide)
  have writeHigh : s.mem.canWrite (lengthsBase s + 8#64) 8 = true := by
    rw [lengthsBase, BitVec.add_assoc]
    exact workspace_write call start stack 792 8 (by decide)
  obtain ⟨y, h, source, length, mem, sameStack, status, cursor⟩ := lengths_arguments s associatedRead writeLow writeHigh
  have atHash : out.pc = base + 0x134#64 := by rw [cursor, atSetup, BitVec.add_assoc]; rfl
  have active : out.status = .Running := status.trans live
  obtain ⟨events, core, path⟩ := wrapper_fragment fragment_layout.2.2.2.2.2.2.2.1 atSetup (call.images.kept start) active
  have history := start.append path
  have address : out.readReg64 .x2 = workspaceBase call.cpu + 784#64 := source.trans (congrArg (· + 784#64) stack)
  have count : count out = 16#64 := length
  have windowRegion : inputRegion out = ⟨workspaceBase call.cpu + BitVec.ofNat 64 784, 16⟩ := by
    unfold inputRegion
    rw [address, count]
    rfl
  have access : Readable out.mem (inputRegion out) := by
    rw [windowRegion]
    exact ⟨slot_valid call 784 16 (by decide), fun p hit =>
      read_of_run call history (call.stackAccess.bytes p (slot_inside call 784 16 (by decide) p hit))⟩
  have apart : (stackRegion (workspaceBase call.cpu) 16).Disjoint (inputRegion out) := by
    rw [windowRegion]
    exact child_slot_disjoint call 16 784 16 (by decide) (by decide)
  have encodedAad := aad_encoding_kept call start
  have associatedBits : s.mem.read64 (s.readReg64 .x22 + 16#64) <<< 3 = BitVec.ofNat 64 (8 * call.associated.bytes.size) := by
    rw [args.associated, encodedAad.count, length_bits]
  have plaintextBits : s.readReg64 .x24 <<< 3 = BitVec.ofNat 64 (8 * call.plaintext.bytes.size) := by
    have word : entryCount call.cpu = BitVec.ofNat 64 call.plaintext.bytes.size := call.inputEncoding.count
    rw [args.count, word, length_bits]
  have encoded : blockAt out.mem (workspaceBase call.cpu + 784#64) = gcmLengths call.associated.bytes.size call.plaintext.bytes.size := by
    rw [mem]
    unfold lengthWords lengthsBase
    rw [stack, associatedBits, plaintextBits]
    exact stored_lengths s.mem _ _ _
  have data : HashData out (lengthPayload call) := by
    refine ⟨by simp only [count, length_payload_size]; rfl, ?_⟩
    intro i within
    rw [address]
    have fits : i < 16 := by simpa only [length_payload_size] using within
    have byte := congrArg (fun v : Vector UInt8 16 => v[i]'fits) encoded
    simp only [blockAt, Vector.getElem_ofFn] at byte
    exact (UInt8.toBitVec_ofBitVec _).symm.trans (congrArg UInt8.toBitVec byte)
  refine ⟨events, path, ⟨⟨⟨.lengths, atHash⟩, active, sameStack.trans stack,
    y.trans (congrArg (· + 768#64) stack), h.trans (congrArg (· + 704#64) stack), access, apart⟩,
    data, hash_lengths_keeps_args args, atHash, address, by rw [count]; rfl, ?_⟩, ?_, ?_⟩
  · intro p outside
    have preserve (m : Arm64.Memory) (offset : Nat) (word : Addr) (lower : 784 ≤ offset) (upper : offset + 8 ≤ 800) :
        (m.write64 (workspaceBase call.cpu + BitVec.ofNat 64 offset) word).cells p = m.cells p :=
      workspace_store_frame call 784 16 offset .X64 lower upper (by decide) p outside m word
    simp only [mem, lengthWords, lengthsBase, stack, BitVec.add_assoc, BitVec.reduceAdd]
    rw [preserve _ 792 _ (by decide) (by decide), preserve _ 784 _ (by decide) (by decide)]
  · rw [core.event_count]; decide +kernel
  · rw [core.decoded_events, hash_lengths_setup_trace s associatedRead writeLow writeHigh, atSetup, stack, args.associated]

end Crypto.AES128GCMAE.ARM64
