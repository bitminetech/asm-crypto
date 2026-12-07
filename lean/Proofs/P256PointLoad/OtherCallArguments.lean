import Proofs.P256PointLoad.OtherCallLayout

namespace Crypto.P256.PointLoad

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem classify : ∀ i : Fin 9, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
  decide +kernel

inductive ArgumentAddress where
  | stack (offset : BitVec 64)
  | output (offset : BitVec 64)
  | encoding
  | coefficient
  deriving DecidableEq

structure ArgumentAddresses where
  result : ArgumentAddress
  left : ArgumentAddress
  right : ArgumentAddress

def argumentAddresses : Fin 9 → ArgumentAddresses
  | 0 => ⟨.output 0, .stack 0, .encoding⟩
  | 1 => ⟨.output 32, .stack 32, .encoding⟩
  | 2 => ⟨.stack 64, .output 0, .output 0⟩
  | 3 => ⟨.stack 0, .stack 64, .output 0⟩
  | 4 => ⟨.stack 96, .output 0, .output 0⟩
  | 5 => ⟨.stack 32, .stack 96, .output 0⟩
  | 6 => ⟨.stack 64, .stack 0, .stack 32⟩
  | 7 => ⟨.stack 0, .stack 64, .coefficient⟩
  | 8 => ⟨.stack 96, .output 32, .output 32⟩

namespace X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def argumentValue (s : Cpu) : ArgumentAddress → Val
  | .stack offset => s.regs.get .rsp + offset
  | .output offset => s.regs.get .rbx + offset
  | .encoding => s.regs.get .r15 + 72#64
  | .coefficient => s.rip + 0x15a3#64

structure PreparedCall (i : Fin 9) (s t : Cpu) : Prop where
  result : t.regs.get .rdi = argumentValue s (argumentAddresses i).result
  left : t.regs.get .rsi = argumentValue s (argumentAddresses i).left
  right : t.regs.get .rdx = argumentValue s (argumentAddresses i).right
  constants : t.regs.get .rcx = s.regs.get .r15
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  pool : t.regs.get .r15 = s.regs.get .r15
  input : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx
  pc : t.rip = s.rip + BitVec.ofNat 64 (((callArguments i).map Instr.len).sum)
  live : t.ms = none

private def withArgument (s : Cpu) (reg : GPR) (value : Val) (length : Nat) : Cpu :=
  { s with regs := s.regs.set reg value, rip := s.rip + BitVec.ofNat 64 length }

private theorem move_state (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (moveArgument dst src) s = withArgument s dst (s.regs.get src) 3 := by
  simp [withArgument, moveArgument, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

private theorem address_state (s : Cpu) (dst src : GPR) (off : Val) (width : Nat) (live : s.ms = none) :
    step (addressArgument dst src off width) s = withArgument s dst (s.regs.get src + off) width := by
  simp [withArgument, addressArgument, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

private theorem coefficient_state (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rdx {ripRel := true, disp := 0x1593}, 7⟩ s = withArgument s .rdx (s.rip + 0x159a#64) 7 := by
  simp [withArgument, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

theorem prepare_arguments (i : Fin 9) (s : Cpu) (live : s.ms = none) :
    PreparedCall i s (execute (callArguments i) s) := by
  rcases classify i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [callArguments, execute, List.foldl_cons, List.foldl_nil, move_state, address_state,
      coefficient_state, withArgument, live, Regs.get_set_ne, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
    constructor <;> simp (config := {decide := true}) [argumentAddresses, argumentValue, withArgument, live,
      Regs.get_set_ne, BitVec.add_assoc]


end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Addr reg_zero)
open Crypto.Poly1305.RISCV64 (execute scalar Op)

def argumentValue (s : CPU) : ArgumentAddress → Addr
  | .stack offset => s.reg 2 + offset
  | .output offset => s.reg 9 + offset
  | .encoding => s.reg 27 + 72#64
  | .coefficient => s.pc + 0x1056#64

structure PreparedCall (i : Fin 9) (s t : CPU) : Prop where
  result : t.reg 10 = argumentValue s (argumentAddresses i).result
  left : t.reg 11 = argumentValue s (argumentAddresses i).left
  right : t.reg 12 = argumentValue s (argumentAddresses i).right
  constants : t.reg 13 = s.reg 27
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  pool : t.reg 27 = s.reg 27
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  pc : t.pc = s.pc + BitVec.ofNat 64 (((callArguments i).map Op.width).sum)

theorem prepare_arguments (i : Fin 9) (s : CPU) : PreparedCall i s (execute (callArguments i) s) := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  rcases classify i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> simp (config := {decide := true}) [callArguments, argumentAddresses, argumentValue,
      moveArgument, addressArgument, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero, BitVec.add_assoc]

end RISCV64
end Crypto.P256.PointLoad
