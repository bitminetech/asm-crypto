import Proofs.BlsG1Uncompress.RISCVHeaderAccess

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)

def HeaderRejected (s : CPU) : Prop :=
  let wire := (s.mem.read8 (s.reg 10#5)).zeroExtend 64
  wire &&& 128#64 = 0#64 ∨
    (wire &&& 128#64 ≠ 0#64 ∧ wire &&& 64#64 ≠ 0#64 ∧ wire ≠ 192#64) ∨
    (s.mem.read8 (s.reg 10#5) = 0xc0#8 ∧
      EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes s)) 1 ≠ true)

theorem header_rejected_paired {base : Addr} {s t : CPU} (pcS : s.pc = base) (pcT : t.pc = base)
    (same : SamePublic s t) (memoryS : CallerMemory s) (memoryT : CallerMemory t)
    (imageS : CallerImage base s) (imageT : CallerImage base t) (invalid : HeaderRejected s) :
    ∃ events left right, events.length ≤ 800 ∧ LinkedRun base (proofView base s) events left ∧
      LinkedRun base (proofView base t) events right ∧ SerialResult s left ∧ SerialResult t right ∧
      SerialABI s left ∧ SerialABI t right := by
  let a := proofView base s
  let b := proofView base t
  have bytesA : callerBytes a = callerBytes s := caller_bytes_view ..
  have bytesB : callerBytes b = callerBytes t := caller_bytes_view ..
  have bytes : callerBytes a = callerBytes b := bytesA.trans (same.bytes.trans bytesB.symm)
  have header := caller_header_eq bytes
  have initial : HeaderRejected a := by
    simpa only [HeaderRejected, a, Crypto.BlsFp6Mul.RISCV64.view_register,
      Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read8, caller_bytes_view] using invalid
  have memA := caller_memory_view base memoryS
  have memB := caller_memory_view base memoryT
  have imgA := caller_image_view imageS
  have imgB := caller_image_view imageT
  have flow := same.flow pcS pcT
  rcases initial with flags | ⟨compressed, infinity, different⟩ | ⟨head, tail⟩
  · have accessA := caller_invalid_compressed memA flags
    have accessB := caller_invalid_compressed memB (by rw [← header]; exact flags)
    obtain ⟨events, eventsLen, left, right, statusA, statusB⟩ := invalid_compressed_entry_return a b pcS pcT flow header
      (caller_wrapper_loaded imgA) (caller_wrapper_loaded imgB)
      (caller_wrapper_grants imgA) (caller_wrapper_grants imgB) accessA accessB
    exact ⟨events, _, _, by omega, .ofLinked left.linked, .ofLinked right.linked,
      result_reject (by rw [← bytesA]; exact invalid_compressed_input_reference a accessA)
        statusA (invalid_compressed_address_stack a).2,
      result_reject (by rw [← bytesB]; exact invalid_compressed_input_reference b accessB)
        statusB (invalid_compressed_address_stack b).2,
      ⟨(invalid_compressed_address_stack a).1, invalid_compressed_saved a⟩,
      ⟨(invalid_compressed_address_stack b).1, invalid_compressed_saved b⟩⟩
  · have accessA := caller_invalid_infinity memA compressed infinity different
    have accessB := caller_invalid_infinity memB (by rw [← header]; exact compressed)
      (by rw [← header]; exact infinity) (by rw [← header]; exact different)
    obtain ⟨events, eventsLen, left, right, statusA, statusB⟩ := invalid_infinity_header_entry a b pcS pcT flow header
      (caller_wrapper_loaded imgA) (caller_wrapper_loaded imgB)
      (caller_wrapper_grants imgA) (caller_wrapper_grants imgB) accessA accessB
    exact ⟨events, _, _, by omega, .ofLinked left.linked, .ofLinked right.linked,
      result_reject (by rw [← bytesA]; exact invalid_infinity_header_reference a accessA)
        statusA (invalid_infinity_header_address_stack a).2,
      result_reject (by rw [← bytesB]; exact invalid_infinity_header_reference b accessB)
        statusB (invalid_infinity_header_address_stack b).2,
      ⟨(invalid_infinity_header_address_stack a).1, invalid_infinity_header_saved a⟩,
      ⟨(invalid_infinity_header_address_stack b).1, invalid_infinity_header_saved b⟩⟩
  · have accessA := caller_invalid_tail memA head tail
    have accessB := caller_invalid_tail memB (header.symm.trans head) (by rw [← bytes]; exact tail)
    obtain ⟨events, eventsLen, left, right, statusA, statusB⟩ := invalid_entry_return_from_input a b pcS pcT flow
      (caller_wrapper_loaded imgA) (caller_wrapper_loaded imgB)
      (caller_wrapper_grants imgA) (caller_wrapper_grants imgB) accessA accessB
    exact ⟨events, _, _, by omega, .ofLinked left.linked, .ofLinked right.linked,
      result_reject (by rw [← bytesA]; exact invalid_input_reference a accessA)
        statusA (invalid_tail_address_stack a).2,
      result_reject (by rw [← bytesB]; exact invalid_input_reference b accessB)
        statusB (invalid_tail_address_stack b).2,
      ⟨(invalid_tail_address_stack a).1, invalid_tail_saved a⟩,
      ⟨(invalid_tail_address_stack b).1, invalid_tail_saved b⟩⟩

end Crypto.BlsG1Uncompress.RISCV64
