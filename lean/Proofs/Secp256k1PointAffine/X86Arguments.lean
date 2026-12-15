import Proofs.Secp256k1PointAffine.X86Frame
import Proofs.P256PointLoad.OtherCallArguments

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (moveArgument addressArgument)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

def slotAddress (s : Cpu) : Operand → Val
  | .x => s.regs.get .rbp
  | .y => s.regs.get .rbp + 32#64
  | .outputX => s.regs.get .rbx
  | .outputY => s.regs.get .rbx + 32#64
  | .inverse => s.regs.get .rsp
  | .rawOne => s.regs.get .rsp + 32#64
  | .decoded => s.regs.get .rsp + 64#64

def withArgument (s : Cpu) (register : GPR) (value : Val) (length : Nat) : Cpu :=
  { s with regs := s.regs.set register value, rip := s.rip + BitVec.ofNat 64 length }

theorem move_state (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    X86.step (moveArgument dst src) s = withArgument s dst (s.regs.get src) 3 := by
  simp [withArgument, moveArgument, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

theorem address_state (s : Cpu) (dst src : GPR) (off : Val) (width : Nat) (live : s.ms = none) :
    X86.step (addressArgument dst src off width) s = withArgument s dst (s.regs.get src + off) width := by
  simp [withArgument, addressArgument, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

theorem slot_step (s : Cpu) (dst : GPR) (src : Operand) (live : s.ms = none) :
    X86.step (slot dst src) s = withArgument s dst (slotAddress s src) (slot dst src).len := by
  cases src <;> simp only [slot, slotAddress, move_state, address_state, live] <;> rfl

structure Prepared (op : Product) (s t : Cpu) : Prop where
  output : t.regs.get .rcx = slotAddress s op.output
  lhs : t.regs.get .rdi = slotAddress s op.left
  rhs : t.regs.get .rsi = slotAddress s op.right
  modulus : t.regs.get .rdx = s.regs.get .r15
  parentOutput : t.regs.get .rbx = s.regs.get .rbx
  parentInput : t.regs.get .rbp = s.regs.get .rbp
  parentModulus : t.regs.get .r15 = s.regs.get .r15
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (((arguments op).map Instr.len).sum)
  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14

theorem prepare (op : Product) (s : Cpu) (live : s.ms = none) :
    Prepared op s (execute (arguments op) s) := by
  constructor <;> simp (config := {decide := true}) [arguments, execute, slot_step, move_state,
    withArgument, live, Regs.get_set_ne, BitVec.add_assoc,
    BitVec.ofNat_add]
  · cases op.output <;> simp [slotAddress, Regs.get_set_ne]
  · cases op.right <;> simp [slotAddress, Regs.get_set_ne]

end Crypto.Secp256k1.PointAffine.X86_64
