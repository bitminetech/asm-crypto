import Proofs.BlsG2Neg.RISCV64Code
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (loaded fetch fetch_loaded decodeAt)

def calleeBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvFp2NegDelta
def callPC (base : Addr) : Addr := base + BitVec.ofNat 64 riscvCallOffset
def resume (base : Addr) : Addr := base + BitVec.ofNat 64 (riscvCallOffset + 4)

theorem call_decodes : decodeAt riscvInstructions riscvCallOffset = some call := by decide +kernel

theorem callee_address (base : Addr) :
    callPC base + BitVec.ofInt 64 (riscvFp2NegDelta - riscvCallOffset) = calleeBase base := by
  rw [callPC, calleeBase, BitVec.add_assoc]
  rfl

theorem resume_pc (base : Addr) : callPC base + 4#64 = resume base := by
  unfold callPC resume
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem fetched_call {base : Addr} (s : CPU) (atCall : s.pc = callPC base)
    (image : loaded riscvInstructions base s) :
    fetch riscvInstructions base s = some call ∧
      call.step s = {s.put 1#5 (resume base) with pc := calleeBase base} := by
  refine ⟨fetch_loaded image atCall (by decide) call_decodes, ?_⟩
  change {s.put 1#5 (s.pc + 4#64) with
    pc := s.pc + BitVec.ofInt 64 (riscvFp2NegDelta - riscvCallOffset)} = _
  rw [atCall, callee_address, resume_pc]

end Crypto.BlsG2Neg.RISCV64
