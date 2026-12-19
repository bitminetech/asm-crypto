import Proofs.BlsCoreVerifyPoint.RISCVCode
import Proofs.BlsFp2Sgn0.RISCVExecute
import Proofs.BlsFp6Mul.RISCVCode
import Proofs.Poly1305.RISCV64CallerFrame

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsCoreVerifyPoint.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (execute execute_append callerEnter caller_enter_execution savedOffset scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot FrameSlot)

def saveFrame := callerEnter 16

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp6Mul.RISCV64 (move)

def entryCode : List Op :=
  saveFrame.map Op.core ++ [move 9 10, move 18 11, move 19 12, move 20 13, move 21 14]

theorem capture_shape : code.take 19 = entryCode := by decide +kernel

structure Captured (s t : CPU) : Prop where
  inputSig : t.reg 12 = s.reg 12
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4
  key : t.reg 10 = s.reg 10
  msg : t.reg 11 = s.reg 11
  savedKey : t.reg 9 = s.reg 10
  savedMsg : t.reg 18 = s.reg 11
  signature : t.reg 19 = s.reg 12
  work : t.reg 20 = s.reg 13
  output : t.reg 21 = s.reg 14
  stack : t.reg 2 = s.reg 2 - 128#64
  memory : t.mem = writeWords s.mem (s.reg 2-112#64) (fun i => s.reg (frameSlot i).register) 13
  pc : t.pc = s.pc + 38#64

theorem capture_effect (s : CPU) : Captured s (Crypto.BlsFp2Sgn0.RISCV64.execute entryCode s) := by
  obtain ⟨regs,pc,mem⟩ := caller_enter_execution s 16
  have known (reg : Reg) : (execute (callerEnter 16) s).reg reg = (s.put 2 (s.reg 2 - 128#64)).reg reg := by
    unfold CPU.reg
    rw [regs]
    rfl
  rw [entryCode, saveFrame, Crypto.BlsFp2Sgn0.RISCV64.execute_append, Crypto.BlsFp2Sgn0.RISCV64.lift_execute]
  constructor <;> simp (config := {decide := true}) [Crypto.BlsFp2Sgn0.RISCV64.execute, move,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, pc_put, pc_advance, reg_advance, known, pc, mem, BitVec.add_assoc, Crypto.Poly1305.RISCV64.savedBase]

#print axioms capture_shape
#print axioms capture_effect

end Crypto.BlsCoreVerifyPoint.RISCV64
