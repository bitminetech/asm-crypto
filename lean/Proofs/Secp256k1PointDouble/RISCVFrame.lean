import Proofs.Secp256k1PointDouble.RISCVExecute
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Secp256k1.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute scalar callerEnter callerLeave checkFragment
  caller_enter_execution caller_leave_execution reservedStack savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 17000
set_option maxHeartbeats 7500000

def setup : List Op :=
  [Crypto.P256.PointLoad.RISCV64.moveArgument 9 11,
    scalar (.auipc 27 4096) 4, scalar (.addi 27 27 (BitVec.ofInt 64 (-0x6b6))) 4,
    scalar (.auipc 26 4096) 4, scalar (.addi 26 26 (BitVec.ofInt 64 (-0x5ae))) 4]

def copyWord (dst src : Reg) (output input : Nat) (loadWidth storeWidth : Nat) : List Op :=
  [scalar (.load .double 5 src (BitVec.ofNat 64 input)) loadWidth,
    scalar (.store .double 5 dst (BitVec.ofNat 64 output)) storeWidth]

def inputCopies : List Op :=
  (List.range 12).flatMap (fun i => copyWord 2 10 (8 * i) (8 * i) 4 2)

def outputCopies : List Op :=
  (List.range 12).flatMap (fun i => copyWord 9 2 (8 * i) (192 + 8 * i) 2 4)

theorem frame_checked :
    checkFragment image 0 (callerEnter 288 ++ setup) = true ∧
      checkFragment image 46 inputCopies = true ∧
      checkFragment image 334 outputCopies = true ∧
      checkFragment image 406 (callerLeave 288) = true := by
  decide +kernel

def openFrame (s : CPU) : CPU := execute (callerEnter 288 ++ setup) s

structure Opened (s t : CPU) : Prop where
  pc : t.pc = s.pc + 46#64
  stack : t.reg 2 = s.reg 2 - 400#64
  output : t.reg 9 = s.reg 11
  input : t.reg 10 = s.reg 10
  pool : t.reg 27 = s.pc + 0x968#64
  coefficient : t.reg 26 = s.pc + 0xa78#64
  memory : t.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

theorem open_frame_effect (s : CPU) : Opened s (openFrame s) := by
  let saved := execute (callerEnter 288) s
  have save := caller_enter_execution s 288
  have registers : saved.regs = (s.put 2 (reservedStack s 288)).regs := save.1
  have savedPC : saved.pc = s.pc + 28#64 := save.2.1
  have savedMemory : saved.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13 :=
    save.2.2
  have old (reg : Reg) (other : reg ≠ 2#5) : saved.reg reg = s.reg reg := by
    have same : saved.reg reg = (s.put 2 (reservedStack s 288)).reg reg := by
      unfold Crypto.RISCV64.CPU.reg
      rw [registers]
    rw [same]
    by_cases zero : reg = 0#5
    · subst reg
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [Crypto.RISCV64.reg_put, zero, other]
  have stack : saved.reg 2#5 = s.reg 2 - 400#64 := by
    have same : saved.reg 2#5 = (s.put 2 (reservedStack s 288)).reg 2#5 := by
      unfold Crypto.RISCV64.CPU.reg
      rw [registers]
    rw [same]
    simp [reservedStack]
  have zero : saved.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero saved
  rw [openFrame, execute_append]
  change Opened s (execute setup saved)
  constructor <;> simp (config := {decide := true}) [setup, execute, scalar,
    Crypto.P256.PointLoad.RISCV64.moveArgument, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero, BitVec.add_assoc,
    savedPC, stack, old 11#5 (by decide), old 10#5 (by decide), savedMemory]

end Crypto.Secp256k1.PointDouble.RISCV64
