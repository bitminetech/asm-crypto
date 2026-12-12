import Proofs.BlsFp2MulFpStandard.X86Frame

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Add.X86_64 (args withArguments args_effect)

def childBase (sha : Bool) (base : Val) : Val := base + BitVec.ofInt 64 (scalarDelta sha)

def callOffset (hi : Bool) : Nat := if hi then 31 else 13
def resume (base : Val) (hi : Bool) : Val := base + BitVec.ofNat 64 (callOffset hi + 5)

def invoked (sha : Bool) (base : Val) (hi : Bool) (s : Cpu) : Cpu :=
  let slot := s.regs.get .rsp - 8#64
  { s with
    regs := s.regs.set .rsp slot
    mem := s.mem.writeSize .q slot (resume base hi)
    rip := childBase sha base }

theorem branch_effect (sha : Bool) (base : Val) (hi : Bool) (s : Cpu)
    (live : s.ms = none) (atBranch : s.rip = base + BitVec.ofNat 64 (callOffset hi))
    (target : canonical (childBase sha base) = true) :
    step (branch sha (callOffset hi)) s = invoked sha base hi s := by
  have dest : s.rip + 5#64 +
      BitVec.ofInt 64 (scalarDelta sha - (callOffset hi : Int) - 5) = childBase sha base := by
    cases sha <;> cases hi <;> simp [atBranch, callOffset, childBase, scalarDelta,
      Image.x86MulDelta, Image.x86ShaMulDelta, BitVec.add_assoc]
  have returned : s.rip + 5#64 = resume base hi := by
    simp [atBranch, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have safe : canonical (s.rip + 5#64 + BitVec.ofInt 64 (scalarDelta sha - (callOffset hi : Int) - 5)) =
      true := dest ▸ target
  rw [branch, step_call_rel _ live safe, invoked, dest, returned]
  rfl

theorem branch_link (sha : Bool) (base : Val) (hi : Bool) (s : Cpu) :
    (invoked sha base hi s).mem.readSize .q ((invoked sha base hi s).regs.get .rsp) = resume base hi := by
  simp only [invoked, Regs.get_set_same]
  exact readSize_writeSize_q _ _ _

theorem branch_preserves_reg (sha : Bool) (base : Val) (hi : Bool) (s : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (invoked sha base hi s).regs.get r = s.regs.get r := by
  simp [invoked, Regs.get_set_ne, Ne.symm other]

theorem entry_pc (s : Cpu) : (entered s).rip = s.rip + BitVec.ofNat 64 (callOffset false) := by
  simp [entered, spills, Crypto.HMACSHA256.X86_64.saveRegister, Crypto.BlsFp2Add.X86_64.remembered,
    callOffset, BitVec.add_assoc]

end Crypto.BlsFp2MulFpStandard.X86_64
