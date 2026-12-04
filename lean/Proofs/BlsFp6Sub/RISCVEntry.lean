import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Proofs.BlsFp6Sub.RISCVCode
import Proofs.BlsFp2Add.RISCVEntry

namespace Crypto.BlsFp6Sub.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Add (Word)
open Crypto.AES128CTR.RISCV64 (run_core runDecoded)
open Crypto.Poly1305.RISCV64 (Op scalar)

def calleeAddr (s : CPU) : Word := s.pc + BitVec.ofInt 64 riscvReferenceDelta

def dispatch (lane : Fin 3) (s : CPU) : CPU := (callInstruction lane).step s

def prepare (lane : Fin 3) (s : CPU) : CPU := runDecoded ((args lane).map .core) s

theorem dispatch_link (lane : Fin 3) (s : CPU) :
    (dispatch lane s).reg 1#5 = s.pc + 4#64 := by
  change (s.put 1#5 (s.pc + 4#64)).reg 1#5 = _
  simp [Crypto.RISCV64.reg_put]

theorem dispatch_target (entry : CPU) (lane : Fin 3) (s : CPU)
    (pc : s.pc = entry.pc + BitVec.ofNat 64 (callOffset lane)) :
    (dispatch lane s).pc = calleeAddr entry := by
  fin_cases lane <;>
    simp [dispatch, callInstruction, calleeAddr, Crypto.AES128CTR.RISCV64.Op.step, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, callOffset, pc,
      riscvReferenceDelta, BitVec.add_assoc]

theorem dispatch_mem (lane : Fin 3) (s : CPU) : (dispatch lane s).mem = s.mem := rfl

theorem dispatch_reg (lane : Fin 3) (s : CPU) (r : Reg) (away : r ≠ 1#5) :
    (dispatch lane s).reg r = s.reg r := by
  change (s.put 1#5 (s.pc + 4#64)).reg r = _
  simp only [Crypto.RISCV64.reg_put, if_neg away]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

set_option maxRecDepth 8192 in
theorem prepare_nonzero (lane : Fin 3) (nonzero : lane.val ≠ 0) (s : CPU) :
    let out := prepare lane s
    let offset := BitVec.ofNat 64 (96 * lane.val)
    out.mem = s.mem ∧ out.pc = s.pc + 12#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 10#5 = s.reg 9#5 + offset ∧ out.reg 11#5 = s.reg 18#5 + offset ∧ out.reg 12#5 = s.reg 19#5 + offset := by
  rw [prepare, run_core]
  simp (config := {decide := true}) [args, nonzero, Crypto.Poly1305.RISCV64.execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, BitVec.add_assoc]

end Crypto.BlsFp6Sub.RISCV64
