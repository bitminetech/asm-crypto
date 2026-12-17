import Proofs.BlsG2Uncompress.RISCVEntry

set_option maxRecDepth 30000

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def signDecision : List Op :=
  [insn (.load .double 5 2 384) 2, insn (.srli 11 19 5) 4,
   insn (.andi 11 11 1) 2, insn (.branch .eq 5 11 14) 4]

theorem sign_decision_code : (code.drop 151).take 4 = signDecision := by decide +kernel

structure SignRouted (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if s.mem.read64 (s.reg 2#5 + 384#64) =
    ((s.reg 19#5 >>> (5 : Nat)) &&& 1#64) then 22#64 else 12#64)
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  header : t.reg 19#5 = s.reg 19#5
  memory : t.mem = s.mem

set_option maxRecDepth 15000 in
theorem route_sign (s : CPU) : SignRouted s (execute signDecision s) := by
  constructor <;>
    simp (config := {decide := true}) [signDecision, execute, insn, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.Width.load,
      reg_put, pc_put, pc_advance, reg_advance, BitVec.add_assoc]
  all_goals split <;> simp_all [CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

#print axioms sign_decision_code
#print axioms route_sign

end Crypto.BlsG2Uncompress.RISCV64
