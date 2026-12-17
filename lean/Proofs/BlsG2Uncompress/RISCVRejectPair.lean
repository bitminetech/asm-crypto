import Proofs.BlsG2Uncompress.RISCVHeaderAccess
import Proofs.BlsG2Uncompress.RISCVSerialABI

set_option maxRecDepth 20000

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)

open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsG2Double (readPoint)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

theorem caller_header (s : CPU) : (callerBytes s)[0] = UInt8.ofBitVec (s.mem.read8 (s.reg 10#5)) := by
  simp only [callerBytes, readMemoryBytes, Vector.getElem_ofFn, BitVec.add_zero]

theorem caller_header_eq {s t : CPU} (same : callerBytes s = callerBytes t) :
    s.mem.read8 (s.reg 10#5) = t.mem.read8 (t.reg 10#5) := by
  have a := congrArg (fun bytes : Input => bytes[0]) same
  change (callerBytes s)[0] = (callerBytes t)[0] at a
  rw [caller_header, caller_header] at a
  exact congrArg UInt8.toBitVec a

structure SerialResult (s out : CPU) : Prop where
  status : out.reg 10#5 = Crypto.BlsG2Uncompress.status (callerBytes s)
  stack : out.reg 2#5 = s.reg 2#5
  coordinates : ∀ point, Crypto.BlsG2Uncompress.reference (callerBytes s) = some point →
    readPoint out.mem (s.reg 11#5) = point

theorem result_reject {s out : CPU} (bad : Crypto.BlsG2Uncompress.reference (callerBytes s) = none)
    (status : out.reg 10#5 = 10#64) (stack : out.reg 2#5 = s.reg 2#5) : SerialResult s out :=
  ⟨by simpa only [Crypto.BlsG2Uncompress.status, bad, Option.isSome_none, Bool.false_eq_true, if_false] using status,
    stack, fun _ h => by
      have impossible := bad.symm.trans h
      cases impossible⟩

theorem result_accept {s out : CPU}
    (point : Crypto.BlsG2Uncompress.reference (callerBytes s) = some (readPoint out.mem (s.reg 11#5)))
    (status : out.reg 10#5 = 0#64) (stack : out.reg 2#5 = s.reg 2#5) : SerialResult s out :=
  ⟨by simpa only [Crypto.BlsG2Uncompress.status, point, Option.isSome_some, if_true] using status,
    stack, fun _ h => Option.some.inj (point.symm.trans h)⟩

structure HeaderResult (s out : CPU) : Prop extends SerialResult s out, SerialABI s out where
  fixed : ∀ r ∈ ([3#5, 4#5] : List Crypto.RISCV64.Reg), out.reg r = s.reg r
  outside : ∀ p, ¬(captureSavedRegion s).Contains p → out.mem.cells p = s.mem.cells p

def HeaderRejected (s : CPU) : Prop :=
  let wire := (s.mem.read8 (s.reg 10#5)).zeroExtend 64
  wire &&& 128#64 = 0#64 ∨
    (wire &&& 128#64 ≠ 0#64 ∧ wire &&& 64#64 ≠ 0#64 ∧ wire ≠ 192#64) ∨
    (s.mem.read8 (s.reg 10#5) = 0xc0#8 ∧
      EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes s)) 1 ≠ true)

theorem header_rejected_paired {base : Addr} {a b : CPU} (pcS : a.pc = base) (pcT : b.pc = base)
    (flow : PublicFlow [0#5, 2#5, 10#5, 11#5] a b) (bytes : callerBytes a = callerBytes b)
    (memA : CallerMemory a) (memB : CallerMemory b)
    (imgA : CodeLoadedAt base a) (imgB : CodeLoadedAt base b)
    (ga : CodeGrants riscvInstructions base a) (gb : CodeGrants riscvInstructions base b)
    (initial : HeaderRejected a) :
    ∃ events left right, events.length ≤ 800 ∧ Replay base a events left ∧
      Replay base b events right ∧ HeaderResult a left ∧ HeaderResult b right := by
  have header := caller_header_eq bytes
  rcases initial with flags | ⟨compressed, infinity, different⟩ | ⟨head, tail⟩
  · have accessA := caller_invalid_compressed memA flags
    have accessB := caller_invalid_compressed memB (by rw [← header]; exact flags)
    obtain ⟨events, eventsLen, left, right, statusA, statusB⟩ := invalid_compressed_entry_return a b pcS pcT flow header
      imgA imgB ga gb accessA accessB
    exact ⟨events, _, _, (by omega), left, right,
      ⟨result_reject (invalid_compressed_input_reference a accessA)
        statusA (invalid_compressed_address_stack a).2,
       ⟨(invalid_compressed_address_stack a).1, invalid_compressed_saved a⟩,
       invalid_compressed_fixed a, fun p => invalid_compressed_outside a p (saved_region_valid memA)⟩,
      ⟨result_reject (invalid_compressed_input_reference b accessB)
        statusB (invalid_compressed_address_stack b).2,
       ⟨(invalid_compressed_address_stack b).1, invalid_compressed_saved b⟩,
       invalid_compressed_fixed b, fun p => invalid_compressed_outside b p (saved_region_valid memB)⟩⟩
  · have accessA := caller_invalid_infinity memA compressed infinity different
    have accessB := caller_invalid_infinity memB (by rw [← header]; exact compressed)
      (by rw [← header]; exact infinity) (by rw [← header]; exact different)
    obtain ⟨events, eventsLen, left, right, statusA, statusB⟩ := invalid_infinity_header_entry a b pcS pcT flow header
      imgA imgB ga gb accessA accessB
    exact ⟨events, _, _, (by omega), left, right,
      ⟨result_reject (invalid_infinity_header_reference a accessA)
        statusA (invalid_infinity_header_address_stack a).2,
       ⟨(invalid_infinity_header_address_stack a).1, invalid_infinity_header_saved a⟩,
       invalid_infinity_header_fixed a, fun p => invalid_infinity_header_outside a p (saved_region_valid memA)⟩,
      ⟨result_reject (invalid_infinity_header_reference b accessB)
        statusB (invalid_infinity_header_address_stack b).2,
       ⟨(invalid_infinity_header_address_stack b).1, invalid_infinity_header_saved b⟩,
       invalid_infinity_header_fixed b, fun p => invalid_infinity_header_outside b p (saved_region_valid memB)⟩⟩
  · have accessA := caller_invalid_tail memA head tail
    have accessB := caller_invalid_tail memB (header.symm.trans head) (by rw [← bytes]; exact tail)
    obtain ⟨events, eventsLen, left, right, statusA, statusB⟩ := invalid_entry_return_from_input a b pcS pcT flow
      imgA imgB ga gb accessA accessB
    exact ⟨events, _, _, (by omega), left, right,
      ⟨result_reject (invalid_input_reference a accessA)
        statusA (invalid_tail_address_stack a).2,
       ⟨(invalid_tail_address_stack a).1, invalid_tail_saved a⟩,
       invalid_tail_fixed a, fun p => invalid_tail_outside a p (saved_region_valid memA)⟩,
      ⟨result_reject (invalid_input_reference b accessB)
        statusB (invalid_tail_address_stack b).2,
       ⟨(invalid_tail_address_stack b).1, invalid_tail_saved b⟩,
       invalid_tail_fixed b, fun p => invalid_tail_outside b p (saved_region_valid memB)⟩⟩

#print axioms caller_header
#print axioms caller_header_eq
#print axioms result_reject
#print axioms result_accept
#print axioms header_rejected_paired

end Crypto.BlsG2Uncompress.RISCV64
