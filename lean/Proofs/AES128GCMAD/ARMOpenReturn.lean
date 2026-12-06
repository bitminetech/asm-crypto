import Proofs.AES128GCMAD.ARMOpenedOutput
import Proofs.AES128GCMAD.ARMRejectTag

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.AES128GCMAE.ARM64 (Addr entryCapacity callStack)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.Reference (gcmAD_accept)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
theorem opened_return {base : Addr} (call : Invocation base) {body s : State} {prior : List InstructionObservation}
    (history : LinkedExecution (imageAt base) call.cpu prior s) (decrypted : Deciphered call body)
    (header : OpenedHeader call body s) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) (matched : tagAccepted call) :
    ∃ events out, LinkedExecution (imageAt base) s events out ∧ Result call out ∧ events = leaveEvents call := by
  have stackShape : stackRegion call.cpu.sp 96 = regionSlice (callStack call.cpu) 1440 96 := by
    rw [callStack, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have keeps (p : Addr) (inside : (stackRegion call.cpu.sp 96).Contains p) :
      s.mem.cells p = (frameMem call.cpu 96#64).cells p := by
    have offWork := fun hit => saved_disjoint_working call p ⟨hit, inside⟩
    have onStack := regionSlice_inside _ _ _ call.stackAccess.valid (by change 1440 + 96 ≤ 1536; decide) p (stackShape ▸ inside)
    have offOutput := fun hit => call.stackOutput p ⟨onStack, hit⟩
    have offPayload := fun hit => offOutput (opened_inside call room p hit)
    have offFields := fun hit => offOutput (written_inside_output call room p (fields_inside_written call room p hit))
    rw [header.mem]
    exact (header_frame call decrypted room p offFields).trans (decrypted.frame p offWork offPayload)
  obtain ⟨events, ret, abi, memory, status, observed⟩ := restore_at_leave call history header.pc header.sp header.live keeps
  have agreed : call.reference = (0, some (openedValue call)) ∧ (openedValue call).WellFormed :=
    gcmAD_accept call.key call.iv call.sealed call.associated (entryCapacity call.cpu).toNat hasTag room matched
  refine ⟨events, runDecoded (callerLeave locals) s, ret, ⟨abi, ?_, ?_, ?_⟩, observed⟩
  · rw [agreed.1]
    exact status.trans header.result
  · intro value encoded
    rw [agreed.1] at encoded
    have eq := Option.some.inj encoded
    subst value
    refine ⟨agreed.2, call.capacity.le, ?_⟩
    rw [memory, header.mem]
    exact opened_output_encoded call decrypted room
  · intro p _ offStack away
    rw [memory, header.mem]
    have written : call.written = openedWritten call := by
      unfold Invocation.written
      rw [agreed.1]
      rfl
    exact opened_memory_frame call decrypted room p offStack (written ▸ away)

end Crypto.AES128GCMAD.ARM64
