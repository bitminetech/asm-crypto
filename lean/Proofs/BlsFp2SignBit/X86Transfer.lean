import Proofs.BlsFp2SignBit.X86Resources

namespace Crypto.BlsFp2SignBit.X86_64

open X86
open Crypto.X86_64 (read64_write64)

def transfer (s : Cpu) (target resume : Val) : Cpu := {s with
  mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) resume
  regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
  rip := target}

theorem transfer_return (s : Cpu) (target resume : Val) :
    (transfer s target resume).mem.readSize .q (stack (transfer s target resume)) = resume := by
  simp only [transfer, stack, Regs.get_set_same, read64_write64]

theorem transfer_stack (s : Cpu) (target resume : Val) :
    stack (transfer s target resume) = stack s - 8#64 := by simp [transfer, stack, Regs.get_set_same]

theorem transfer_reg (s : Cpu) (target resume : Val) (r : GPR) (distinct : r ≠ .rsp) :
    (transfer s target resume).regs.get r = s.regs.get r := Regs.get_set_ne _ _ _ _ (Ne.symm distinct)

end Crypto.BlsFp2SignBit.X86_64
