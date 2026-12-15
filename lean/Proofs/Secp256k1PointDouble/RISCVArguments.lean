import Proofs.Secp256k1PointDouble.Code
import Proofs.Secp256k1PointDouble.RISCVSail
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.Secp256k1.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero)
open Crypto.Poly1305.RISCV64 (Op execute scalar checkFragment)
open Crypto.P256.PointLoad.RISCV64 (moveArgument addressArgument)
open PointDoubleImage.RISCV64 (callSites)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

def argumentAddress (s : CPU) (slot : Slot) : Addr :=
  if slot.val = 9 then s.reg 26
  else s.reg 2 + BitVec.ofNat 64 (32 * slot.val)

private theorem address_step (s : CPU) (dst : Reg) (slot : Slot) :
    (argument dst slot).step s = (s.advance 2).put dst (argumentAddress s slot) := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  by_cases coefficient : slot.val = 9 <;> by_cases start : slot.val = 0 <;>
    simp [argument, argumentAddress, coefficient, start, moveArgument, addressArgument, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, zero]

structure Prepared (op : Operation) (s t : CPU) : Prop where
  output : t.reg 13 = argumentAddress s op.dst
  lhs : t.reg 10 = argumentAddress s op.left
  rhs : t.reg 11 = argumentAddress s op.right
  modulus : t.reg 12 = s.reg 27
  parentOutput : t.reg 9 = s.reg 9
  parentCoefficient : t.reg 26 = s.reg 26
  parentModulus : t.reg 27 = s.reg 27
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 8#64

theorem prepare (op : Operation) (s : CPU) : Prepared op s (execute (arguments op) s) := by
  have modulus_step (before : CPU) :
      (moveArgument 12 27).step before = (before.advance 2).put 12 (before.reg 27) := by
    have zero : before.reg 0#5 = 0#64 := reg_zero before
    simp [moveArgument, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, zero]
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil, address_step, modulus_step]
  constructor <;> simp (config := {decide := true}) [argumentAddress, BitVec.add_assoc]
  all_goals rfl

abbrev CallIndex := Fin 18

def operation (i : CallIndex) : Operation := schedule[i.val]'(i.isLt)
def callOffset (i : CallIndex) : Nat := callSites[i.val]!
def argumentOffset (i : CallIndex) : Nat := callOffset i - 8

def jump (i : CallIndex) : Op :=
  .core (.core (.jal 1 (BitVec.ofInt 64 (target (operation i).kind - (callOffset i : Int)))))

theorem call_checked (i : CallIndex) :
    checkFragment image (argumentOffset i) (arguments (operation i) ++ [jump i]) = true := by
  have all : ∀ j : CallIndex,
      checkFragment image (argumentOffset j) (arguments (operation j) ++ [jump j]) = true := by decide +kernel
  exact all i

end Crypto.Secp256k1.PointDouble.RISCV64
