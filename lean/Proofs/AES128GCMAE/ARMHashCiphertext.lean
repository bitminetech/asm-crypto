import Proofs.AES128GCMAE.ARMHashAAD
import Proofs.AES128GCMAE.ARMHashData

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded addWithCarry64_add)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Reference (gcmCiphertext aes128Expand gcmRequired gcmCiphertext_size)
open AES128GHASH.ARM64 (inputRegion count)

def referenceCiphertext {base : Addr} (call : Invocation base) : ByteArray :=
  gcmCiphertext (aes128Expand call.key) call.iv call.plaintext.bytes

theorem ciphertext_reference_size {base : Addr} (call : Invocation base) :
    (referenceCiphertext call).size = call.plaintext.bytes.size := gcmCiphertext_size _ _ _

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2100000 in
private theorem select_ciphertext_effect (s : State) :
    let out := runDecoded hashCiphertext s
    out.readReg64 .x0 = s.sp + 768#64 ∧ out.readReg64 .x1 = s.sp + 704#64 ∧
      out.readReg64 .x2 = s.readReg64 .x25 ∧ out.readReg64 .x3 = s.readReg64 .x24 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 16#64 := by
  simp (config := {decide := true}) [hashCiphertext, addOffset, move, runDecoded,
    execInstWithSvc, execAddSubImm, execAddSubShift, evalAddSub, evalLogical,
    addWithCarry64_add, State.readReg, State.writeReg, shiftVal, shift64,
    Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x24, Reg.x25, BitVec.add_assoc]

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2900000 in
theorem place_hash_ciphertext {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu prior s) (atSetup : s.pc = base + 0xf0#64)
    (stack : s.sp = workspaceBase call.cpu) (live : s.status = .Running) (args : WorkRegisters call.cpu s)
    (payload : s.readReg64 .x25 = (ciphertextPayload call).base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat)
    (bytes : ∀ i (inside : i < (referenceCiphertext call).size),
      s.mem.read8 ((ciphertextPayload call).base + BitVec.ofNat 64 i) = (referenceCiphertext call)[i].toBitVec) :
    let out := runDecoded hashCiphertext s
    ∃ obs, LinkedExecution (imageAt base) s obs out ∧ HashWindow call out ∧
      HashData out (referenceCiphertext call) ∧ WorkRegisters call.cpu out ∧ out.pc = base + 0x100#64 ∧ out.mem = s.mem ∧ obs.length ≤ 4 ∧
      out.readReg64 .x2 = (ciphertextPayload call).base ∧ (count out).toNat = call.plaintext.bytes.size ∧
      obs = hashCiphertextEvents (base + 0xf0#64) (workspaceBase call.cpu) := by
  let out := runDecoded hashCiphertext s
  obtain ⟨y, h, source, length, mem, sameStack, status, cursor⟩ := select_ciphertext_effect s
  have atHash : out.pc = base + 0x100#64 := by rw [cursor, atSetup, BitVec.add_assoc]; rfl
  have active : out.status = .Running := status.trans live
  obtain ⟨events, core, path⟩ := wrapper_fragment fragment_layout.2.2.2.2.2.2.1 atSetup (call.images.kept start) active
  have history := start.append path
  have sourceAddr : out.readReg64 .x2 = (ciphertextPayload call).base := source.trans payload
  have byteCount : (count out).toNat = call.plaintext.bytes.size := by
    change (out.readReg64 .x3).toNat = _
    rw [length, args.count]
    exact input_count call
  have selected : inputRegion out = ciphertextPayload call := by unfold inputRegion; rw [sourceAddr, byteCount]; rfl
  have access : Readable out.mem (inputRegion out) := by
    rw [selected]
    exact ⟨ciphertext_payload_valid call room, fun p inside =>
      read_of_run call history (call.outputAccess.bytes p (ciphertext_payload_inside call room p inside))⟩
  have apart : (stackRegion (workspaceBase call.cpu) 16).Disjoint (inputRegion out) := by
    rw [selected]
    intro p hit
    exact call.stackOutput p ⟨child_inside call 16 (by decide) p hit.1, ciphertext_payload_inside call room p hit.2⟩
  have data : HashData out (referenceCiphertext call) := by
    refine ⟨(ciphertext_reference_size call).trans byteCount.symm, ?_⟩
    intro i within
    rw [sourceAddr, mem]
    exact bytes i within
  refine ⟨events, path, ⟨⟨.ciphertext, atHash⟩, active, sameStack.trans stack,
    y.trans (congrArg (· + 768#64) stack), h.trans (congrArg (· + 704#64) stack), access, apart⟩,
    data, hash_ciphertext_keeps_args args, atHash, mem, ?_, sourceAddr, byteCount, ?_⟩
  · rw [core.event_count]; decide +kernel
  · rw [core.decoded_events, hash_ciphertext_setup_trace, atSetup, stack]

end Crypto.AES128GCMAE.ARM64
