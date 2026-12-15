import Proofs.Secp256k1LiftX.Plan
import Proofs.Secp256k1LiftX.RISCVPaths

namespace Crypto.Secp256k1.LiftX.RISCV64

set_option maxRecDepth 19000
set_option maxHeartbeats 10500000

private theorem classify : ∀ i : CallIndex, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  decide +kernel

open Crypto.RISCV64 (CPU Addr reg_zero)
open Crypto.Poly1305.RISCV64 (execute scalar Op)
open Crypto.P256.PointLoad.RISCV64 (moveArgument addressArgument)

def slotAddress (s : CPU) (slot : Slot) : BitVec 64 :=
  (match slot.owner with
   | .stack => s.reg 2
   | .output => s.reg 9) + BitVec.ofNat 64 slot.offset

def argumentValue (s : CPU) : Operand → BitVec 64
  | .slot slot => slotAddress s slot
  | .encoding => s.reg 27 + 72#64
  | .seven => s.pc + 4032#64
  | .exponent => s.pc + 4078#64

structure PreparedCall (i : CallIndex) (s t : CPU) : Prop where
  left : t.reg 10 = slotAddress s (plan i).left
  right : t.reg 11 = argumentValue s (plan i).right
  constants : t.reg 12 = s.reg 27
  result : t.reg 13 = slotAddress s (plan i).result
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  pool : t.reg 27 = s.reg 27
  tag : t.reg 19 = s.reg 19
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (((callArguments i).map Op.width).sum)

theorem prepare_arguments (i : CallIndex) (s : CPU) : PreparedCall i s (execute (callArguments i) s) := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  rcases classify i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> simp (config := {decide := true}) [callArguments, plan, slotAddress, Slot.owner, Slot.offset, argumentValue,
      moveArgument, addressArgument, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero, BitVec.add_assoc]

end Crypto.Secp256k1.LiftX.RISCV64
