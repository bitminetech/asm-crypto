import Proofs.Secp256k1PointDouble.Code
import Proofs.P256PointLoad.OtherCallArguments

namespace Crypto.Secp256k1.PointDouble.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (moveArgument addressArgument)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

def argumentAddress (s : Cpu) (slot : Slot) : Val :=
  if slot.val = 9 then s.regs.get .r14
  else s.regs.get .rsp + BitVec.ofNat 64 (32 * slot.val)

def withArgument (s : Cpu) (register : GPR) (value : Val) (length : Nat) : Cpu :=
  { s with regs := s.regs.set register value, rip := s.rip + BitVec.ofNat 64 length }

theorem move_state (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    X86.step (moveArgument dst src) s = withArgument s dst (s.regs.get src) 3 := by
  simp [withArgument, moveArgument, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

private theorem address_state (s : Cpu) (dst src : GPR) (off : Val) (width : Nat) (live : s.ms = none) :
    X86.step (addressArgument dst src off width) s = withArgument s dst (s.regs.get src + off) width := by
  simp [withArgument, addressArgument, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

theorem argument_step (s : Cpu) (dst : GPR) (slot : Slot) (live : s.ms = none) :
    X86.step (argument dst slot) s =
      withArgument s dst (argumentAddress s slot) (argument dst slot).len := by
  by_cases coefficient : slot.val = 9
  · rw [argument, argumentAddress, if_pos coefficient, if_pos coefficient, move_state _ _ _ live]
    rfl
  · rw [argument, argumentAddress, if_neg coefficient, if_neg coefficient, address_state _ _ _ _ _ live]
    simp only [addressArgument, Nat.mul_comm]

structure Prepared (op : Operation) (s t : Cpu) : Prop where
  output : t.regs.get .rcx = argumentAddress s op.dst
  lhs : t.regs.get .rdi = argumentAddress s op.left
  rhs : t.regs.get .rsi = argumentAddress s op.right
  modulus : t.regs.get .rdx = s.regs.get .r15
  parentOutput : t.regs.get .rbx = s.regs.get .rbx
  parentCoefficient : t.regs.get .r14 = s.regs.get .r14
  parentModulus : t.regs.get .r15 = s.regs.get .r15
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (((arguments op).map Instr.len).sum)

theorem prepare (op : Operation) (s : Cpu) (live : s.ms = none) :
    Prepared op s (execute (arguments op) s) := by
  constructor <;> simp (config := {decide := true}) [arguments, execute, argument_step, move_state,
    withArgument, argumentAddress, live, Regs.get_set_ne, BitVec.add_assoc,
    BitVec.ofNat_add]

end Crypto.Secp256k1.PointDouble.X86_64
