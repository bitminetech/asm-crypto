import Proofs.Secp256k1PointAffine.RISCVFrame
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero)
open Crypto.Poly1305.RISCV64 (Op execute scalar checkFragment)
open Crypto.P256.PointLoad.RISCV64 (moveArgument addressArgument)
open PointAffineImage.RISCV64 (callSites)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

def slotAddress (s : CPU) : Operand → Addr
  | .x => s.reg 18
  | .y => s.reg 18 + 32#64
  | .outputX => s.reg 9
  | .outputY => s.reg 9 + 32#64
  | .inverse => s.reg 2
  | .rawOne => s.reg 2 + 32#64
  | .decoded => s.reg 2 + 64#64

private theorem slot_step (s : CPU) (dst : Reg) (src : Operand) :
    (slot dst src).step s = (s.advance (slot dst src).width).put dst (slotAddress s src) := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  cases src <;> simp [slot, slotAddress, moveArgument, addressArgument, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, zero] <;> rfl

structure Prepared (op : Product) (s t : CPU) : Prop where
  output : t.reg 13 = slotAddress s op.output
  lhs : t.reg 10 = slotAddress s op.left
  rhs : t.reg 11 = slotAddress s op.right
  modulus : t.reg 12 = s.reg 21
  parentOutput : t.reg 9 = s.reg 9
  parentInput : t.reg 18 = s.reg 18
  parentModulus : t.reg 21 = s.reg 21
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (((arguments op).map Op.width).sum)
  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

theorem prepare (op : Product) (s : CPU) : Prepared op s (execute (arguments op) s) := by
  have modulus_step (before : CPU) :
      (moveArgument 12 21).step before = (before.advance 2).put 12 (before.reg 21) := by
    have zero : before.reg 0#5 = 0#64 := reg_zero before
    simp [moveArgument, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, zero]
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil, slot_step, modulus_step]
  constructor <;> simp (config := {decide := true}) [slotAddress, BitVec.add_assoc]
  all_goals first | rfl | (cases op.output <;> simp [slotAddress]) | (cases op.right <;> simp [slotAddress]) |
    (simp [arguments, BitVec.ofNat_add, BitVec.add_assoc]; rfl)

end Crypto.Secp256k1.PointAffine.RISCV64
