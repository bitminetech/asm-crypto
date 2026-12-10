import Proofs.BlsG1Uncompress.RISCVWireBits
import Proofs.BlsG1Uncompress.RISCVFiniteTailAccess

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsG1Uncompress.ARM64 (readMemoryBytes)

def callerBytes (s : CPU) : FieldElement := readMemoryBytes s.mem (s.reg 10#5)

@[simp] theorem caller_bytes_view (base : Addr) (s : CPU) : callerBytes (proofView base s) = callerBytes s := by
  apply Vector.ext
  intro i fits
  simp only [callerBytes, readMemoryBytes, Vector.getElem_ofFn, Crypto.BlsFp6Mul.RISCV64.view_register,
    Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read8]

theorem caller_header (s : CPU) : (callerBytes s)[0] = UInt8.ofBitVec (s.mem.read8 (s.reg 10#5)) := by
  simp only [callerBytes, readMemoryBytes, Vector.getElem_ofFn, BitVec.add_zero]

theorem caller_header_eq {s t : CPU} (same : callerBytes s = callerBytes t) :
    s.mem.read8 (s.reg 10#5) = t.mem.read8 (t.reg 10#5) := by
  have a := congrArg (fun bytes : FieldElement => bytes[0]) same
  change (callerBytes s)[0] = (callerBytes t)[0] at a
  rw [caller_header, caller_header] at a
  exact congrArg UInt8.toBitVec a

theorem finite_wire {base : Addr} {s : CPU} (h : CallerMemory s) :
    (((finiteView base s).reg 19#5 >>> (5 : Nat)) &&& 1#64) =
      BitVec.ofNat 64 (decide ((callerBytes s)[0] &&& 0x20 ≠ 0)).toNat := by
  let start := proofView base s
  have access := caller_entry_access (caller_memory_view base h)
  have outside := access.inputOutside 0 (by decide)
  simp only [BitVec.add_zero] at outside
  rw [Crypto.BlsFp6Mul.RISCV64.view_register, (finite_entry_state start).2.2.2.1, entry_header_of_input start access.savedValid outside]
  rw [caller_header]
  simpa only [start, Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.BlsFp6Mul.RISCV64.view_mem,
    Crypto.BlsFp6Mul.RISCV64.restricted_read8] using wire_sign (s.mem.read8 (s.reg 10#5))

end Crypto.BlsG1Uncompress.RISCV64
