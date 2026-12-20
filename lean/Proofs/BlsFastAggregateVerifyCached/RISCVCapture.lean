import Proofs.BlsFastAggregateVerifyCached.RISCVCode
import Proofs.BlsFp2Sgn0.RISCVExecute
import Proofs.BlsFp6Mul.RISCVCode
import Proofs.Poly1305.RISCV64CallerFrame

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (execute execute_append callerEnter caller_enter_execution savedOffset scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot FrameSlot)

def saveFrame := callerEnter 288

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp6Mul.RISCV64 (move)

def entryCode : List Op :=
  saveFrame.map Op.core

theorem capture_shape : code.take 14 = entryCode := by decide +kernel

structure Captured (s t : CPU) : Prop where
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4
  key : t.reg 10 = s.reg 10
  indices : t.reg 11 = s.reg 11
  cache : t.reg 12 = s.reg 12
  message : t.reg 13 = s.reg 13
  signature : t.reg 14 = s.reg 14
  work : t.reg 15 = s.reg 15
  output : t.reg 16 = s.reg 16
  stack : t.reg 2 = s.reg 2 - 400#64
  memory : t.mem = writeWords s.mem (s.reg 2-112#64) (fun i => s.reg (frameSlot i).register) 13
  pc : t.pc = s.pc + 28#64

theorem capture_effect (s : CPU) : Captured s (Crypto.BlsFp2Sgn0.RISCV64.execute entryCode s) := by
  obtain ⟨regs,pc,mem⟩ := caller_enter_execution s 288
  have known (reg : Reg) : (execute (callerEnter 288) s).reg reg = (s.put 2 (s.reg 2 - 400#64)).reg reg := by
    unfold CPU.reg
    rw [regs]
    rfl
  rw [entryCode, saveFrame, Crypto.BlsFp2Sgn0.RISCV64.lift_execute]
  constructor <;> simp (config := {decide := true}) [reg_put, known, pc, mem, Crypto.Poly1305.RISCV64.savedBase]

#print axioms capture_shape
#print axioms capture_effect

end Crypto.BlsFastAggregateVerifyCached.RISCV64
