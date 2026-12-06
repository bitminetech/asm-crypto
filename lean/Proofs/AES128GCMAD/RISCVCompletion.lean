import Proofs.AES128GCMAD.RISCVAuthenticated
import Proofs.AES128GCMAD.RISCVRestore
import Proofs.AES128GCMAD.RISCVWritePlaintext

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (CtrXorSchedule runDecoded observations executeCtrXor ctrXorEvents encrypt4Budget)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperStack wrapperSavedMemory wrapperOutputCapacity wrapperReturn WrapperReturnResult)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference (ByteList aes128Expand gcmAD_accept gcmAD_wrongTag)

structure Completion {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  returned : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  status : out.reg 10#5 = BitVec.ofNat 64 call.reference.1
  output : ∀ value : ByteList, call.reference.2 = some value →
    value.WellFormed ∧ value.size ≤ call.outputExtent ∧ EncodedByteList out.mem (outputBuffer call.cpu call.outputExtent).base value
  frame : ∀ p, ¬(callStack call.cpu).Contains p → ¬call.written.Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem untouched_frame {base : Addr} (call : Invocation base) (p : Addr) (outside : ¬(callStack call.cpu).Contains p) :
    (wrapperSavedMemory call.cpu).cells p = call.cpu.mem.cells p :=
  writeWords_outside _ _ _ _ _ (outside_saved call p outside)

private theorem outside_working {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬(callStack call.cpu).Contains p) : ¬(workingRegion call.cpu).Contains p := by
  intro inside
  exact outside ((stack_slot call 0 1488 (by decide)).2 p inside)

theorem complete_rejection {base : Addr} (call : Invocation base) {s : CPU} {events : List (List Access)} {status : Nat}
    (path : NativePath call call.cpu events s) (pc : s.pc = wrapperPC base 0x278) (stack : s.reg 2#5 = wrapperStack call.cpu)
    (word : s.reg 10#5 = BitVec.ofNat 64 status) (rejected : call.reference = (status, none))
    (preserved : ∀ p, ¬(workingRegion call.cpu).Contains p → s.mem.cells p = (wrapperSavedMemory call.cpu).cells p) :
    NativePath call call.cpu (events ++ observations returnCode s) (wrapperReturn s) ∧ Completion call (wrapperReturn s) := by
  obtain ⟨back, result⟩ := restore_native call path pc stack (fun i j => preserved _ (saved_byte_location call i j).2)
  refine ⟨path.add_wrapper back, ⟨result.link, result.stack, result.registers, ?_, ?_, ?_⟩⟩
  · rw [rejected, result.status, word]
  · intro value encoded
    rw [rejected] at encoded
    cases encoded
  · intro p outside _
    rw [result.memory]
    exact (preserved p (outside_working call p outside)).trans (untouched_frame call p outside)

structure OpenTrace {base : Addr} (call : Invocation base) (events : List (List Access)) : Prop where
  stages : ∃ (checked entry deciphered header : CPU) (tested : List (List Access)),
    CheckedTrace call checked tested ∧ TagChecked call checked ∧ entry = runDecoded decipherArgs checked ∧
    NativePath call call.cpu (tested ++ observations decipherArgs checked) entry ∧
    PlacedDecipher call entry ∧ CtrXorSchedule entry (aes128Expand call.key) ∧
    deciphered = executeCtrXor entry ∧ DecipherResult call entry deciphered ∧
    (ctrXorEvents entry).length ≤ 79 + (344 + encrypt4Budget) * ((call.sealed.bytes.size - 16 + 63) / 64) ∧
    header = runDecoded plaintextHeaderOps deciphered ∧ HeaderResult deciphered header ∧
    events = (((tested ++ observations decipherArgs checked) ++ ctrXorEvents entry) ++
      observations plaintextHeaderOps deciphered) ++ observations returnCode header

private theorem original_capacity {base : Addr} (call : Invocation base) {out : CPU}
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat)
    (kept : ∀ p, ¬(workingRegion call.cpu).Contains p → ¬(successWritten call).Contains p →
      out.mem.cells p = (wrapperSavedMemory call.cpu).cells p) :
    out.mem.read64 (call.cpu.reg 14#5) = wrapperOutputCapacity call.cpu := by
  unfold wrapperOutputCapacity
  apply read64_eq_of_cells
  intro i
  let p := call.cpu.reg 14#5 + BitVec.ofNat 64 i.val
  have extent := room.trans call.capacity
  have outputHit : (outputBuffer call.cpu call.outputExtent).Contains p :=
    caller_region_contains_offset _ call.outputAccess.valid i.val (by
      change i.val < call.outputExtent
      have := i.isLt
      omega)
  have noStack : ¬(callStack call.cpu).Contains p := fun inside => call.stackOutput p ⟨inside, outputHit⟩
  have noWrite : ¬(successWritten call).Contains p := by
    intro inside
    let capacity := Crypto.HMACSHA256.regionSlice (outputBuffer call.cpu call.outputExtent) 0 8
    have valid := Crypto.HMACSHA256.regionSlice_valid _ 0 8 call.outputAccess.valid (by
      change 0 + 8 ≤ call.outputExtent
      omega)
    have hit : capacity.Contains p := by
      have point := caller_region_contains_offset _ valid i.val i.isLt
      simpa only [capacity, Crypto.HMACSHA256.regionSlice, outputBuffer, Nat.cast_zero, BitVec.add_zero] using point
    exact regionSlices_disjoint _ 0 8 8 (16 + (call.sealed.bytes.size - 16)) call.outputAccess.valid (by decide)
      (by change 8 + (16 + (call.sealed.bytes.size - 16)) ≤ call.outputExtent; omega) p ⟨hit, inside⟩
  exact (kept p (outside_working call p noStack) noWrite).trans (untouched_frame call p noStack)

attribute [local irreducible] runDecoded executeCtrXor

set_option maxRecDepth 12500 in
set_option maxHeartbeats 5200000 in
theorem complete_open {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) (valid : matched call) :
    ∃ events out, NativePath call call.cpu events out ∧ Completion call out ∧ OpenTrace call events := by
  obtain ⟨tested, checked, authenticated, tag, timedTag, unchangedTag⟩ := check_native call hasTag room
  let entry := runDecoded decipherArgs checked
  let plaintext := executeCtrXor entry
  let output := runDecoded plaintextHeaderOps plaintext
  obtain ⟨args, placed, material⟩ := decipher_entry call authenticated tag valid
  have intoCtr := authenticated.add_wrapper args
  obtain ⟨native, ctrCount, deciphered⟩ := decipher_run call intoCtr placed room material
  have throughCtr : NativePath call entry (ctrXorEvents entry) plaintext := by
    have loaded := NativePath.aes native (call.permissions.preserved intoCtr.keeps_permission) (intoCtr.keeps_cipher call)
      (fun r => intoCtr.keeps_placement (call.cipherPlacement r)) (.done _)
    simpa only [List.append_nil] using loaded
  have through := intoCtr.append throughCtr
  obtain ⟨header, printed, returnPc⟩ := header_native call through deciphered room
  have beforeReturn := through.add_wrapper header
  have unchanged (p : Addr) (offStack : ¬(workingRegion call.cpu).Contains p)
      (offWrite : ¬(successWritten call).Contains p) : output.mem.cells p = (wrapperSavedMemory call.cpu).cells p := by
    have offCtr : ¬(Crypto.AES128CTR.RISCV64.ctrStackRegion entry).Contains p := by
      rw [decipher_stack call placed]
      exact outside_work call p offStack 64 608 (by decide)
    have offBody : ¬(plaintextPayload call).Contains p := fun hit => offWrite (payload_inside_written call room p hit)
    have offHeader : ¬(outputHeader call).Contains p := fun hit => offWrite (header_inside_written call room p hit)
    have extent : 24 ≤ call.outputExtent := by have := room.trans call.capacity; omega
    have memory : entry.mem = checked.mem := (decipher_args_effect checked).memory
    rw [show output.mem = _ from printed.memory, header_preserves_cell call deciphered.work extent p offHeader,
      deciphered.frame p offCtr offBody, memory]
    exact unchangedTag p offStack
  have frame i j := saved_byte_location call i j
  obtain ⟨returning, restored⟩ := restore_native call beforeReturn returnPc
    (printed.stack.trans deciphered.stack) (fun i j => unchanged _ (frame i j).2 (fun hit =>
      call.stackOutput _ ⟨(frame i j).1, written_inside_output call room _ hit⟩))
  have checkedReference := gcmAD_accept call.key call.iv call.sealed call.associated
    (wrapperOutputCapacity call.cpu).toNat hasTag room valid
  have reference : call.reference = (0, some (plaintextValue call)) := checkedReference.1
  have encoded := header_encoded call deciphered printed room (original_capacity call room unchanged)
  refine ⟨_, _, beforeReturn.add_wrapper returning, ⟨restored.link, restored.stack, restored.registers, ?_, ?_, ?_⟩,
    ⟨checked, entry, plaintext, output, tested, timedTag, tag, rfl, intoCtr, placed, ?_, rfl, deciphered, ctrCount, rfl, printed, rfl⟩⟩
  · rw [reference, restored.status, printed.status]
  · intro value agrees
    rw [reference] at agrees
    have same := Option.some.inj agrees
    subst value
    refine ⟨checkedReference.2, call.capacity, ?_⟩
    rw [restored.memory]
    exact encoded
  · intro p offStack offWritten
    have offWrite : ¬(successWritten call).Contains p := by
      have identity : call.written = successWritten call := by simp [Invocation.written, reference, successWritten]
      rwa [← identity]
    rw [restored.memory]
    exact (unchanged p (outside_working call p offStack) offWrite).trans (untouched_frame call p offStack)
  · intro r b
    rw [placed.keys]
    exact material.keys r b

end Crypto.AES128GCMAD.RISCV64
