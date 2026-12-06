import Proofs.AES128GCMAE.RISCVAcceptedBody
import Proofs.AES128GCMAE.RISCVOutputEncoding
import Proofs.AES128GCMAE.RISCVPlatform

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.AES128CTR.RISCV64 (run_core observations)
open Crypto.Reference (gcmRequired gcmAE gcmAE_accept)

theorem written_output {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) (p : Addr)
    (h : call.written.Contains p) : (outputBuffer call.cpu call.outputExtent).Contains p := by
  have limit := room.trans call.capacity
  unfold gcmRequired at limit
  unfold Invocation.written at h
  rw [if_neg (Nat.not_lt.mpr room)] at h
  exact regionSlice_inside _ 8 _ call.outputAccess.valid (by change 8 + (32 + call.plaintext.bytes.size) ≤ call.outputExtent; omega) p h

theorem accepted_capacity {base : Addr} (call : Invocation base) {s : CPU} (body : AcceptedBody call s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    s.mem.read64 (call.cpu.reg 14#5) = wrapperOutputCapacity call.cpu := by
  have size := call.headers
  have read : s.mem.read64 (call.cpu.reg 14#5 + BitVec.ofNat 64 0) =
      call.cpu.mem.read64 (call.cpu.reg 14#5 + BitVec.ofNat 64 0) := by
    apply output_read64_preserved call _ _ 0 (by omega)
    intro p hit
    have output := regionSlice_inside _ 0 8 call.outputAccess.valid
      (by change 0 + 8 ≤ call.outputExtent; omega) p hit
    have offStack : ¬(callStack call.cpu).Contains p := fun h => call.stackOutput p ⟨h, output⟩
    have offWork : ¬(workingRegion call.cpu).Contains p :=
      fun h => offStack ((stack_slot call 0 1488 (by decide)).2 p h)
    have roomBound := room.trans call.capacity
    unfold gcmRequired at roomBound
    have offCipher : ¬(ciphertextPayload call).Contains p := fun h =>
      output_word_disjoint call 0 8 24 call.plaintext.bytes.size (by omega) (by omega) (.inl (by decide)) p ⟨hit, h⟩
    exact (body.frame p offWork offCipher).trans
      (writeWords_outside _ _ _ _ p (outside_saved call p offStack))
  change s.mem.read64 (call.cpu.reg 14#5 + 0#64) = call.cpu.mem.read64 (call.cpu.reg 14#5 + 0#64) at read
  rwa [BitVec.add_zero] at read

private theorem return_saved {base : Addr} (call : Invocation base) {s : CPU} (body : AcceptedBody call s)
    (writeback : WritebackResult call s (outputReady s))
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∀ (i : Fin 13) (j : Fin 8),
      let p := savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      (outputReady s).mem.cells p = (wrapperSavedMemory call.cpu).cells p := by
  intro i j
  let p := savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  let saves := regionSlice (callStack call.cpu) 1488 104
  have fit : 8 * i.val + j.val < 104 := by have := i.isLt; have := j.isLt; omega
  have here : saves.Contains p := by
    change saves.Contains (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, saved_address]
    exact caller_region_contains_offset _ (stack_slot call 1488 104 (by decide)).1 _ fit
  have stack := (stack_slot call 1488 104 (by decide)).2 p here
  have offWork : ¬(workingRegion call.cpu).Contains p := fun h =>
    regionSlices_disjoint _ 0 1488 1488 104 call.stackAccess.valid (by decide)
      (by change 1488 + 104 ≤ 1600; decide) p ⟨h, here⟩
  have offCipher : ¬(ciphertextPayload call).Contains p := fun h =>
    call.stackOutput p ⟨stack, (ciphertext_payload_geometry call room).2 p h⟩
  have offWritten : ¬call.written.Contains p := fun h => call.stackOutput p ⟨stack, written_output call room p h⟩
  exact (congrArg (fun m : Arm64.Memory => m.cells p) writeback.memory).trans
    ((write_output_frame call s room p offWritten).trans (body.frame p offWork offCipher))

theorem accepted_return {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (body : AcceptedBody call s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ events, NativePath call call.cpu events (wrapperReturn (outputReady s)) ∧
      WrapperReturnResult call.cpu (outputReady s) (wrapperReturn (outputReady s)) ∧
      WritebackResult call s (outputReady s) ∧ events = (prior ++ writebackEvents s) ++ observations returnCode (outputReady s) := by
  obtain ⟨write, result⟩ := writeback_native call path body.pc body.state.stack body.state.work body.state.payload room
  have beforeRet := path.add_wrapper write
  have reads (i : Fin 13) : (outputReady s).mem.canRead (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [saved_address, BitVec.add_assoc, ← show BitVec.ofNat 64 1488 = 1488#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_read _ _ call.stackAccess.valid (fun p h => beforeRet.keeps_read p (call.stackAccess.bytes p h)) _ 8
      (by change 1488 + 8 * i.val + 8 ≤ 1600; have := i.isLt; omega)
  have back := wrapper_segment call beforeRet boundary_fragments.2.2.2 result.pc (return_grants call result.stack reads)
  rw [returnCode, run_core] at back
  have returned := wrapper_return_effect call.cpu (outputReady s) result.stack call.link (return_saved call body result room)
  exact ⟨_, beforeRet.add_wrapper back, returned, result, rfl⟩

end Crypto.AES128GCMAE.RISCV64
