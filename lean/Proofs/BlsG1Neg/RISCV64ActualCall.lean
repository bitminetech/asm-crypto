import Proofs.BlsG1Neg.RISCV64ActualCode
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsG1Neg.RISCV64Actual

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (loaded fetch fetch_loaded decodeAt)

def calleeBase (base : Addr) : Addr := base + BitVec.ofInt 64 (44592 : Int)
def callPC (base : Addr) : Addr := base + BitVec.ofNat 64 (116 : Nat)
def resume (base : Addr) : Addr := base + BitVec.ofNat 64 ((116 : Nat) + 4)

theorem call_decodes : decodeAt image (116 : Nat) = some call := by decide +kernel

theorem callee_address (base : Addr) :
    callPC base + BitVec.ofInt 64 ((44592 : Int) - (116 : Nat)) = calleeBase base := by
  rw [callPC, calleeBase, BitVec.add_assoc]
  rfl

theorem resume_pc (base : Addr) : callPC base + 4#64 = resume base := by
  unfold callPC resume
  rw [BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem fetched_call {base : Addr} (s : CPU) (atCall : s.pc = callPC base)
    (loadedImage : loaded image base s) :
    fetch image base s = some call ∧
      call.step s = {s.put 1#5 (resume base) with pc := calleeBase base} := by
  refine ⟨fetch_loaded loadedImage atCall (by decide) call_decodes, ?_⟩
  change {s.put 1#5 (s.pc + 4#64) with
    pc := s.pc + BitVec.ofInt 64 ((44592 : Int) - (116 : Nat))} = _
  rw [atCall, callee_address, resume_pc]

end Crypto.BlsG1Neg.RISCV64Actual
