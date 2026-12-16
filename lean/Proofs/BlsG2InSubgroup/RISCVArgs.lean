import Proofs.BlsG2InSubgroup.RISCVBlocks
import Proofs.BlsG2InSubgroup.Effects


set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (scalar execute)

def bank (s : CPU) := locations (s.reg 18) (s.reg 19) (s.reg 9)

structure Prepared (n : Site) (s t : CPU) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 (callOffset n - startOffset n.val)
  memory : t.mem = s.mem
  stack : t.reg 2 = if n.val = 1 then s.reg 2 - 288#64 else s.reg 2
  flag : t.reg 20 = s.reg 20
  src : t.reg 18 = s.reg 18
  work : t.reg 19 = s.reg 19
  dst : t.reg 9 = s.reg 9
  args : Arguments (bank s) (t.reg 10) (t.reg 11) (t.reg 12) (op n)

theorem setup_effect (n : Site) (s : CPU) :
    Prepared n s (execute (setup (op n)) s) := by
  fin_cases n <;> constructor <;>
    simp (config := {decide := true}) [op,plan,setup,arg,addrReg,Slot.offset,bank,locations,Arguments,
      startOffset,callOffset,Crypto.BlsG2InSubgroupImage.riscvCalls,execute,BitVec.add_assoc,
      Crypto.X25519.Invert.RISCV64.Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg]
  bv_omega

#print axioms setup_effect
end Crypto.BlsG2InSubgroup.RISCV64
