import Proofs.AES128GCMAD.X86HashState
import Proofs.AES128GCMAD.X86LengthSetup
import Proofs.AES128GCMAE.X86HashData

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.X86_64 (Event byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (staticEvents)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperStack workspace_address callStack aadBuffer inputBuffer blockAt
  message_equals associatedAccesses lengthAccesses)
open Crypto.Reference (gcmBlockValue gcmLengths gcmEncryptedPayload gcmEncryptedPayload_size)
open AES128GHASH (ethUpdate)
open AES128GHASH.X86_64 (inputRegion message)

def HashSite.input {base : Val} (call : Invocation base) : HashSite → Region
  | .aad => aadPayload call
  | .ciphertext => ciphertextPayload call
  | .lengths => lengthRegion call.cpu

def HashSite.setupEvents {base : Val} (call : Invocation base) : HashSite → List Event
  | .aad => staticEvents (wrapperPC base 0x11d) associatedArgs (associatedAccesses (call.cpu.regs.get .rcx))
  | .ciphertext => staticEvents (wrapperPC base 0x140) authenticationArgs (authenticationAccesses (call.cpu.regs.get .rdx))
  | .lengths => staticEvents (wrapperPC base 0x163) lengthArgs (lengthAccesses (wrapperStack call.cpu) (call.cpu.regs.get .rcx))

structure AuthTrace {base : Val} (call : Invocation base) (site : HashSite) (out : Cpu) (events : List Event) : Prop where
  phase : ∃ s child, inputRegion s = site.input call ∧ HashPhaseTrace call site s out child ∧ events = site.setupEvents call ++ child

def aadValue {base : Val} (call : Invocation base) := ethUpdate 0 (hashKey call) call.associated.bytes
def textValue {base : Val} (call : Invocation base) := ethUpdate (aadValue call) (hashKey call) (gcmEncryptedPayload call.sealed.bytes)

def lengthBlock {base : Val} (call : Invocation base) :=
  gcmLengths call.associated.bytes.size (call.sealed.bytes.size - 16)

def authenticationValue {base : Val} (call : Invocation base) :=
  AES128GHASH.mul (textValue call ^^^ gcmBlockValue (lengthBlock call)) (hashKey call)

def lengthPayload {base : Val} (call : Invocation base) : ByteArray := ⟨(lengthBlock call).toArray⟩

theorem length_payload_size {base : Val} (call : Invocation base) : (lengthPayload call).size = 16 :=
  Vector.size_toArray (lengthBlock call)

private theorem length_update {base : Val} (call : Invocation base) :
    ethUpdate (textValue call) (hashKey call) (lengthPayload call) = authenticationValue call := by
  unfold ethUpdate authenticationValue
  rw [length_payload_size]
  change AES128GHASH.mul (textValue call ^^^ AES128GHASH.ethPaddedBlock (lengthPayload call) 0) (hashKey call) = _
  congr 2

private theorem aad_message {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) :
    message s.mem (aadPayload call).base (aadPayload call).bytes = call.associated.bytes := by
  apply message_equals _ _ _ _ rfl
  intro i fits
  have orig := (aad_encoding_kept call start).bytes ⟨i, fits⟩
  simpa only [aadPayload, regionSlice, aadBuffer, BitVec.ofNat_add, BitVec.add_assoc,
    byteView_read, getElem!_pos call.associated.bytes i fits] using orig

private theorem ciphertext_message {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) :
    message s.mem (ciphertextPayload call).base (ciphertextPayload call).bytes = gcmEncryptedPayload call.sealed.bytes := by
  apply message_equals _ _ _ _ (gcmEncryptedPayload_size _).symm
  intro i fits
  have inside : i < call.sealed.bytes.size := by rw [gcmEncryptedPayload_size] at fits; omega
  have source := (input_encoding_kept call start).bytes ⟨i, inside⟩
  change _ = ((call.sealed.bytes.extract 0 (call.sealed.bytes.size - 16))[i]'fits).toBitVec
  simp only [ByteArray.getElem_extract, Nat.zero_add]
  simpa only [ciphertextPayload, regionSlice, inputBuffer, BitVec.ofNat_add, BitVec.add_assoc,
    byteView_read, getElem!_pos call.sealed.bytes i inside] using source

private theorem length_message {base : Val} (call : Invocation base) (s : Cpu)
    (input : inputRegion s = lengthRegion call.cpu)
    (payload : blockAt s.mem (wrapperStack call.cpu + 784#64) = lengthBlock call) :
    message s.mem (inputRegion s).base (inputRegion s).bytes = lengthPayload call := by
  have regionBase : (lengthRegion call.cpu).base = wrapperStack call.cpu + 784#64 := by
    rw [lengthRegion, regionSlice, workspace_address, BitVec.add_assoc]
    rfl
  rw [input, regionBase]
  apply message_equals _ _ _ _ (length_payload_size call).symm
  intro i inside
  have fits : i < 16 := by rwa [length_payload_size] at inside
  have data := congrArg (fun block : EthLib.Cryptography.Aes.Block => block[i]) payload
  have check := congrArg UInt8.toBitVec data
  simpa only [blockAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, lengthPayload, Vector.getElem_toArray] using check

attribute [local irreducible] execute message Mem.writeSize Mem.readSize

set_option maxRecDepth 11500 in
private theorem aad_run {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (before : HashState call s 0)
    (pc : s.rip = wrapperPC base 0x11d) :
    ∃ out events, LinkedReplay (family base) call.authority s events out ∧
      out.rip = wrapperPC base 0x140 ∧ HashState call out (aadValue call) ∧ AuthTrace call .aad out events := by
  obtain ⟨setup, args, pos, input⟩ := place_aad_hash call start pc before.live before.stack before.work
  have link : (regionSlice (callStack call.cpu) 656 8).Disjoint (inputRegion (execute associatedArgs s)) := by
    rw [input]
    intro p pair
    exact call.separate p (.inl ((stack_slot call 656 8 (by decide)).2 _ pair.1))
      (.inr (.inr (.inr (.inl ((aad_payload_geometry call).2 _ pair.2)))))
  obtain ⟨out, _, phase, _, effect, trace⟩ := hash_phase .aad call (start.append setup) pos args link
  have next := effect.updated (before.same_memory (associated_args_memory s before.live) args)
  rw [input, aad_message call (start.append setup)] at next
  exact ⟨out, _, setup.append phase, effect.returns, next, ⟨_, _, input, trace, rfl⟩⟩

set_option maxRecDepth 11500 in
private theorem ciphertext_run {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (before : HashState call s (aadValue call))
    (pc : s.rip = wrapperPC base 0x140) :
    ∃ out events, LinkedReplay (family base) call.authority s events out ∧
      out.rip = wrapperPC base 0x163 ∧ HashState call out (textValue call) ∧ AuthTrace call .ciphertext out events := by
  obtain ⟨setup, args, pos, input⟩ := place_ciphertext_hash call start pc before.live before.stack before.work
  have link : (regionSlice (callStack call.cpu) 656 8).Disjoint (inputRegion (execute authenticationArgs s)) := by
    rw [input]
    intro p pair
    exact call.separate p (.inl ((stack_slot call 656 8 (by decide)).2 _ pair.1))
      (.inr (.inr (.inl ((ciphertext_payload_geometry call).2 _ pair.2))))
  obtain ⟨out, _, phase, _, effect, trace⟩ := hash_phase .ciphertext call (start.append setup) pos args link
  have next := effect.updated (before.same_memory (authentication_args_memory s before.live) args)
  rw [input, ciphertext_message call (start.append setup)] at next
  exact ⟨out, _, setup.append phase, effect.returns, next, ⟨_, _, input, trace, rfl⟩⟩

set_option maxRecDepth 11500 in
set_option maxHeartbeats 4000000 in
private theorem length_run {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (before : HashState call s (textValue call))
    (pc : s.rip = wrapperPC base 0x163) :
    ∃ out events, LinkedReplay (family base) call.authority s events out ∧
      out.rip = wrapperPC base HashSite.lengths.returnOffset ∧ HashState call out (authenticationValue call) ∧
      AuthTrace call .lengths out events := by
  let ready := execute lengthArgs s
  obtain ⟨setup, args, atCall, input, payload⟩ := place_length_hash call start pc before.live before.stack before.work
  have link : (regionSlice (callStack call.cpu) 656 8).Disjoint (inputRegion ready) := by
    rw [input, lengthRegion]
    exact regionSlices_disjoint _ 656 8 1448 16 call.stackAccess.valid (by decide) (by change 1448 + 16 ≤ 1536; decide)
  have frame := length_args_frame call before.live before.stack
  have state : HashState call ready (textValue call) := by
    refine ⟨args.stack, args.live, args.work, ?_, ?_, ?_⟩
    · unfold accumulator
      have agree : blockAt ready.mem (wrapperStack call.cpu + 768#64) = blockAt s.mem (wrapperStack call.cpu + 768#64) := by
        apply block_at_congr
        intro i fits
        apply frame
        intro overlap
        have addr := Crypto.ARM64.Imported.caller_region_contains_offset _ (workspace_region call 768 16 (by decide)).1 i fits
        change (workSlot (wrapperStack call.cpu) 768 16).Contains _ at addr
        rw [workspace_slot_eq] at addr
        exact regionSlices_disjoint _ 1432 16 1448 16 call.stackAccess.valid (by decide)
          (by change 1448 + 16 ≤ 1536; decide) _ ⟨addr, overlap⟩
      rw [agree]
      exact before.accum
    · apply before.material.preserved
      intro p inMaterial
      apply frame
      intro overlap
      rcases inMaterial with here | here <;> rw [workspace_slot_eq] at here
      · exact regionSlices_disjoint _ 664 736 1448 16 call.stackAccess.valid (by decide)
          (by change 1448 + 16 ≤ 1536; decide) _ ⟨here, overlap⟩
      · exact regionSlices_disjoint _ 1448 16 1464 16 call.stackAccess.valid (by decide)
          (by change 1464 + 16 ≤ 1536; decide) _ ⟨overlap, here⟩
    · intro p away
      exact (frame p (outside_work call p away 1448 16 (by decide))).trans (before.frame p away)
  obtain ⟨out, _, phase, _, effect, trace⟩ := hash_phase .lengths call (start.append setup) atCall args link
  have next := effect.updated state
  rw [length_message call ready input payload, length_update] at next
  exact ⟨out, _, setup.append phase, effect.returns, next, ⟨_, _, input, trace, rfl⟩⟩

structure AuthenticationTrace {base : Val} (call : Invocation base) (out : Cpu) (events : List Event) : Prop where
  phases : ∃ a b aadEvents ctEvents lenEvents, AuthTrace call .aad a aadEvents ∧ AuthTrace call .ciphertext b ctEvents ∧
    AuthTrace call .lengths out lenEvents ∧ events = (aadEvents ++ ctEvents) ++ lenEvents

theorem authenticate {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (first : FirstMaterial call s) :
    ∃ out events, LinkedReplay (family base) call.authority s events out ∧
      out.rip = wrapperPC base HashSite.lengths.returnOffset ∧ HashState call out (authenticationValue call) ∧
      AuthenticationTrace call out events := by
  obtain ⟨_, _, aad, next, material, traceA⟩ := aad_run call start first.hashState first.pc
  obtain ⟨_, _, text, more, material, traceB⟩ := ciphertext_run call (start.append aad) material next
  obtain ⟨out, _, lengths, endPc, material, traceC⟩ := length_run call ((start.append aad).append text) material more
  exact ⟨out, _, (aad.append text).append lengths, endPc, material, ⟨_, _, _, _, _, traceA, traceB, traceC, rfl⟩⟩

end Crypto.AES128GCMAD.X86_64
