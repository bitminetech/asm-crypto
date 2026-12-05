import Proofs.BlsFp2MulFp.CallSites
import Proofs.BlsFp2MulFp.RISCVCode
import Proofs.BlsFp2MulNr.RISCVEntry

namespace Crypto.BlsFp2MulFp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_zero)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append run_core)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution reservedStack savedBase scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 18000

structure Prepared (site : Site) (s t : CPU) : Prop where
  destination : t.reg 10 = s.reg 9 + BitVec.ofNat 64 site.offset
  left : t.reg 11 = s.reg 18 + BitVec.ofNat 64 site.offset
  right : t.reg 12 = s.reg 19
  stack : t.reg 2 = s.reg 2
  resultPointer : t.reg 9 = s.reg 9
  leftPointer : t.reg 18 = s.reg 18
  scalarPointer : t.reg 19 = s.reg 19
  memory : t.mem = s.mem

set_option maxHeartbeats 7000000 in
theorem arguments_ready (site : Site) (s : CPU) :
    Prepared site s (runDecoded (arguments site) s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [arguments, address, move,
      Site.offset, runDecoded, scalar, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.reg, CPU.put, CPU.advance]

abbrev riscvOp := call

def riscvCallee (_ : Site) (base : Addr) : Addr := base + BitVec.ofInt 64 riscvMulDelta

theorem call_state (site : Site) (s : CPU) :
    (riscvOp site).step s =
      { (s.put 1#5 (s.pc + 4#64)) with pc := s.pc + BitVec.ofInt 64 (riscvMulDelta - site.rvOffset) } := by
  cases site <;> rfl

theorem call_link (site : Site) (s : CPU) : ((riscvOp site).step s).reg 1#5 = s.pc + 4#64 := by
  rw [call_state]
  change (s.put 1#5 (s.pc + 4#64)).reg 1#5 = _
  rw [reg_put, if_neg (by decide), if_pos rfl]

theorem call_register (site : Site) (s : CPU) (r : Reg) (other : r ≠ 1#5) :
    ((riscvOp site).step s).reg r = s.reg r := by
  rw [call_state]
  change (s.put 1#5 (s.pc + 4#64)).reg r = _
  simp only [reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, reg_zero]
  · rfl

theorem call_pc (site : Site) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.rvOffset) : ((riscvOp site).step s).pc = riscvCallee site base := by
  rw [call_state, riscvCallee]
  cases site <;> (change s.pc + _ = _; rw [pc, BitVec.add_assoc]; rfl)

theorem call_memory (site : Site) (s : CPU) : ((riscvOp site).step s).mem = s.mem := by
  simp only [call_state, Crypto.RISCV64.memory_put]

end Crypto.BlsFp2MulFp.RISCV64
