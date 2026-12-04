import Proofs.BlsFp12Conjugate.X86Code
import X86.Effects

namespace Crypto.BlsFp12Conjugate.X86_64

open X86

def calleeAddr (base : Val) : Val := base + BitVec.ofInt 64 x86ReferenceDelta
def resume (base : Val) : Val := base + 550#64

def called (base : Val) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
           mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base)
           rip := calleeAddr base }

theorem call_effect (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 545#64) (valid : canonical (calleeAddr base) = true) :
    step call s = called base s := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (x86ReferenceDelta - 545 - 5) = calleeAddr base := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc, calleeAddr]
    rfl
  have back : s.rip + 5#64 = resume base := by rw [pc, BitVec.add_assoc]; rfl
  have canonicalTarget : canonical (s.rip + 5#64 + BitVec.ofInt 64 (x86ReferenceDelta - 545 - 5)) = true :=
    target ▸ valid
  rw [call, step_call_rel _ live canonicalTarget, called, target, back]
  rfl

theorem called_return (base : Val) (s : Cpu) :
    (called base s).mem.readSize .q ((called base s).regs.get .rsp) = resume base := by
  simp only [called, Regs.get_set_same]
  exact readSize_writeSize_q _ _ _

theorem called_register (base : Val) (s : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (called base s).regs.get r = s.regs.get r := by
  simp [called, Regs.get_set_ne, Ne.symm other]

end Crypto.BlsFp12Conjugate.X86_64
