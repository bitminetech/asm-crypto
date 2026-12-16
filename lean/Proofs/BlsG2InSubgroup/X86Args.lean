import Proofs.BlsG2InSubgroup.X86Blocks
import Proofs.BlsG2InSubgroup.Effects
import Proofs.BlsFp2Add.X86Entry

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2InSubgroup.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Add.X86_64 (lea_reg)

def bank (s : Cpu) := locations (s.regs.get .rbp) (s.regs.get .r12) (s.regs.get .rbx)

structure Prepared (n : Site) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 (callOffset n - startOffset n.val)
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  src : t.regs.get .rbp = s.regs.get .rbp
  work : t.regs.get .r12 = s.regs.get .r12
  flag : t.regs.get .r13 = s.regs.get .r13
  dst : t.regs.get .rbx = s.regs.get .rbx
  live : t.ms = none
  args : Arguments (bank s) (t.regs.get .rdi) (t.regs.get .rsi) (t.regs.get .rdx) (op n)

theorem setup_effect (n : Site) (s : Cpu) (live : s.ms = none) :
    Prepared n s (execute (setup (op n)) s) := by
  fin_cases n <;> constructor <;>
    simp (config := {decide := true}) [op,plan,setup,arg,addrReg,Slot.offset,bank,locations,Arguments,
      startOffset,callOffset,Crypto.BlsG2InSubgroupImage.x86Calls,execute,BitVec.add_assoc,
      lea_reg,Regs.get_set_ne,Regs.get_set_same,live] <;> rfl

#print axioms setup_effect
end Crypto.BlsG2InSubgroup.X86_64
