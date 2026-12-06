import Proofs.AES128GCMAD.ARMHashCompose

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded addWithCarry64_add)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside stackRegion)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.AES128GCMAE.ARM64 (Addr Readable workspaceBase callStack inputBuffer hashCiphertext addOffset move HashData hash_ciphertext_setup_trace)
open Crypto.Reference (gcmEncryptedPayload gcmEncryptedPayload_size)
open AES128GHASH (ethUpdate)
open AES128GHASH.ARM64 (inputRegion count)

private theorem hash_arguments (s : State) :
    let out := runDecoded hashCiphertext s
    out.readReg64 .x0 = s.sp + 768#64 ∧ out.readReg64 .x1 = s.sp + 704#64 ∧
      out.readReg64 .x2 = s.readReg64 .x25 ∧ out.readReg64 .x3 = s.readReg64 .x24 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 16#64 := by
  simp (config := {decide := true}) [hashCiphertext, addOffset, move, runDecoded,
    execInstWithSvc, execAddSubImm, evalAddSub, evalLogical,
    addWithCarry64_add, State.readReg, State.writeReg, shiftVal, shift64,
    Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x24, Reg.x25, BitVec.add_assoc]

private theorem ciphertext_extent {base : Addr} (call : Invocation base) :
    call.sealed.offset + (call.sealed.bytes.size - 16) ≤ call.sealedExtent := by
  have := call.sealedLayout.2.2.1
  have := call.sealedLayout.2.2.2
  have := call.sealedSize
  omega

private theorem sealed_after_hash {base : Addr} (call : Invocation base) {s : State} {value : AES128GHASH.Block}
    (initial : HashPrefix call s value) : EncodedByteList s.mem (inputBuffer call.cpu call.sealedExtent).base call.sealed := by
  apply call.sealedEncoding.preserved call.sealedLayout call.sealedSize call.sealedAccess.valid
  intro p inside
  exact initial.frame p (fun stack => call.separate p (.inl stack) (.inr (.inr (.inl inside))))

set_option maxRecDepth 11000 in
set_option maxHeartbeats 4000000 in
theorem authenticate_ciphertext {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    {value : AES128GHASH.Block} (start : LinkedExecution (imageAt base) call.cpu prior s)
    (initial : HashPrefix call s value) (pc : s.pc = base + 0xe0#64) :
    ∃ obs out, LinkedExecution (imageAt base) s obs out ∧ out.pc = base + 0xf4#64 ∧
      HashPrefix call out (ethUpdate value (hashKeyValue call) (gcmEncryptedPayload call.sealed.bytes)) ∧
      HashPhaseTrace call .ciphertext obs := by
  let ready := runDecoded hashCiphertext s
  obtain ⟨y, h, source, length, mem, stack, live, next⟩ := hash_arguments s
  have atHash : ready.pc = base + BitVec.ofNat 64 HashSite.ciphertext.call.offset := by rw [next, pc, BitVec.add_assoc]; rfl
  have active : ready.status = .Running := live.trans initial.live
  obtain ⟨front, frontReplay, placed⟩ := wrapper_fragment fragment_layout.2.2.2.2.2.2.1 pc (call.images.kept start) active
  have history := start.append placed
  have sourceAddr : ready.readReg64 .x2 = (ciphertextPayload call).base := source.trans initial.cursor
  have byteCount : (count ready).toNat = call.sealed.bytes.size - 16 := by
    change (ready.readReg64 .x3).toNat = _
    rw [length]
    exact initial.work.count
  have selected : inputRegion ready = ciphertextPayload call := by unfold inputRegion; rw [sourceAddr, byteCount]; rfl
  have inSealed (p : Addr) (hit : (ciphertextPayload call).Contains p) :=
    regionSlice_inside _ _ _ call.sealedAccess.valid (ciphertext_extent call) p hit
  have access : Readable ready.mem (inputRegion ready) := by
    rw [selected]
    exact ⟨regionSlice_valid _ _ _ call.sealedAccess.valid (ciphertext_extent call), fun p hit =>
      read_of_run history (call.sealedAccess.bytes p (inSealed p hit))⟩
  have apart : (stackRegion (workspaceBase call.cpu) 16).Disjoint (inputRegion ready) := by
    rw [selected]
    intro p hit
    exact call.separate p (.inl (child_inside call 16 (by decide) p hit.1)) (.inr (.inr (.inl (inSealed p hit.2))))
  have window : HashWindow call .ciphertext ready :=
    ⟨atHash, active, stack.trans initial.stack, y.trans (congrArg (· + 768#64) initial.stack),
      h.trans (congrArg (· + 704#64) initial.stack), access, apart⟩
  have sealed := sealed_after_hash call initial
  have data : HashData ready (gcmEncryptedPayload call.sealed.bytes) := by
    refine ⟨(gcmEncryptedPayload_size _).trans byteCount.symm, ?_⟩
    intro i within
    have size : i < call.sealed.bytes.size := by rw [gcmEncryptedPayload_size] at within; omega
    rw [sourceAddr, mem]
    simp only [ciphertextPayload, regionSlice, BitVec.add_assoc, ← BitVec.ofNat_add]
    have read := sealed.bytes ⟨i, size⟩
    change _ = ((call.sealed.bytes.extract 0 (call.sealed.bytes.size - 16))[i]'(by exact within)).toBitVec
    simp only [ByteArray.getElem_extract, Nat.zero_add]
    simpa only [getElem!_pos call.sealed.bytes i size] using read
  have material : HashPrefix call ready value := by
    refine ⟨active, window.stack, initial.work.frame (decoded_register_frame _ _ _ (by decide +kernel)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((decoded_register_frame (fun i => i == 25) hashCiphertext s (by decide +kernel)).regs 25#5 (by decide)).trans initial.cursor
    · rw [mem]; exact initial.accumulator
    · rw [mem]; exact initial.key
    · rw [mem]; exact initial.mask
    · exact initial.decipher.keep (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem)
    · intro p away; rw [mem]; exact initial.localFrame p away
  obtain ⟨body, out, hashed, returned, bounded, trace⟩ := update_hash call .ciphertext history window (gcmEncryptedPayload call.sealed.bytes) data
  have observed : front ++ body = hashSetupEvents call .ciphertext ++ body := by
    rw [frontReplay.decoded_events, hash_ciphertext_setup_trace, pc, initial.stack]
    rfl
  refine ⟨front ++ body, out, placed.append hashed, ?_, material.updated returned,
    ⟨ready, out, body, observed, trace, window, sourceAddr, byteCount,
      by simpa only [gcmEncryptedPayload_size] using bounded⟩⟩
  rw [returned.returns, atHash, BitVec.add_assoc]
  rfl

end Crypto.AES128GCMAD.ARM64
