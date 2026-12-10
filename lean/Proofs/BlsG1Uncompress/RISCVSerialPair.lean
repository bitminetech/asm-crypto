import Proofs.BlsG1Uncompress.RISCVRejectPair
import Proofs.BlsG1Uncompress.RISCVInfinityPair

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)

theorem wire_header_eq {header : BitVec 8} (h : header.zeroExtend 64 = 192#64) : header = 0xc0#8 := by
  have k := congrArg (fun b : BitVec 64 => b.setWidth 8) h
  simpa using k

theorem serial_paired {base : Addr} {s t : CPU} (pcS : s.pc = base) (pcT : t.pc = base)
    (same : SamePublic s t)
    (memoryS : CallerMemory s) (memoryT : CallerMemory t)
    (imageS : CallerImage base s) (imageT : CallerImage base t)
    (ramS : ∀ p, (scope base s).protected p → RAMWindow p 1)
    (ramT : ∀ p, (scope base t).protected p → RAMWindow p 1) :
    ∃ events left right, LinkedRun base (proofView base s) events left ∧
      LinkedRun base (proofView base t) events right ∧ SerialResult s left ∧ SerialResult t right := by
  let head := s.mem.read8 (s.reg 10#5)
  by_cases compressed : head.zeroExtend 64 &&& 128#64 = 0#64
  · exact header_rejected_paired pcS pcT same memoryS memoryT imageS imageT (Or.inl compressed)
  by_cases finite : head.zeroExtend 64 &&& 64#64 = 0#64
  · apply finite_paired pcS pcT same memoryS memoryT imageS imageT ramS ramT
    · rw [caller_header]
      exact (wire_compressed head).mp compressed
    · rw [caller_header]
      exact (wire_finite head).mp finite
  by_cases canonical : head.zeroExtend 64 = 192#64
  · have h := wire_header_eq canonical
    by_cases tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes s)) 1 = true
    · exact infinity_paired pcS pcT same memoryS memoryT imageS imageT h tail
    · exact header_rejected_paired pcS pcT same memoryS memoryT imageS imageT (Or.inr (Or.inr ⟨h, tail⟩))
  · exact header_rejected_paired pcS pcT same memoryS memoryT imageS imageT
      (Or.inr (Or.inl ⟨compressed, finite, canonical⟩))

end Crypto.BlsG1Uncompress.RISCV64
