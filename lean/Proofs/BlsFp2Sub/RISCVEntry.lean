import Proofs.BlsFp2Sub.RISCVCode
import Proofs.BlsFp2Add.RISCVEntry

namespace Crypto.BlsFp2Sub.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Add (Word)
open Crypto.BlsFp2Add.RISCV64 (callOffset)
open Crypto.Poly1305.RISCV64 (Op)

def calleeAddr (s : CPU) : Word := s.pc + BitVec.ofInt 64 riscvReferenceDelta

def dispatch (upper : Bool) (s : CPU) : CPU := (callInstruction upper).step s

theorem dispatch_link (upper : Bool) (s : CPU) :
    (dispatch upper s).reg 1#5 = s.pc + 4#64 := by
  change (s.put 1#5 (s.pc + 4#64)).reg 1#5 = _
  simp [Crypto.RISCV64.reg_put]

theorem dispatch_target (base : CPU) (upper : Bool) (s : CPU)
    (pc : s.pc = base.pc + BitVec.ofNat 64 (callOffset upper)) :
    (dispatch upper s).pc = calleeAddr base := by
  cases upper <;>
    simp [dispatch, callInstruction, calleeAddr, Crypto.AES128CTR.RISCV64.Op.step, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, callOffset, pc,
      riscvReferenceDelta, BitVec.add_assoc]

theorem dispatch_mem (upper : Bool) (s : CPU) : (dispatch upper s).mem = s.mem := rfl

theorem dispatch_reg (upper : Bool) (s : CPU) (r : Reg) (away : r ≠ 1#5) :
    (dispatch upper s).reg r = s.reg r := by
  change (s.put 1#5 (s.pc + 4#64)).reg r = _
  simp only [Crypto.RISCV64.reg_put, if_neg away]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

end Crypto.BlsFp2Sub.RISCV64
