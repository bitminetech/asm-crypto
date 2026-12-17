import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCapacity

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Instruction Branch reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

structure GuardKept (s u : CPU) : Prop where
  memory : u.mem = s.mem
  stack : u.reg 2#5 = s.reg 2#5
  gp : u.reg 3#5 = s.reg 3#5
  tp : u.reg 4#5 = s.reg 4#5
  commitments : u.reg 9#5 = s.reg 9#5
  commitmentIndices : u.reg 18#5 = s.reg 18#5
  cellIndices : u.reg 19#5 = s.reg 19#5
  cells : u.reg 20#5 = s.reg 20#5
  proofs : u.reg 21#5 = s.reg 21#5
  dest : u.reg 22#5 = s.reg 22#5
  result : u.reg 23#5 = s.reg 23#5
  m : u.reg 24#5 = s.reg 24#5
  n : u.reg 25#5 = s.reg 25#5

theorem guard_kept (s : CPU) :
    GuardKept s (guardRun s) := by
  rw [guardRun,enter_bytes,capacity_bytes]
  constructor <;> simp (config := {decide := true}) [enterOps,capacityOps,FrInverse.RISCV64.run,Op.step,scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Branch.taken, BitVec.ult,reg_advance,reg_put,pc_advance,Crypto.RISCV64.pc_put,
    BitVec.add_assoc,show s.reg 0#5 = 0#64 from reg_zero s, Crypto.RISCV64.Width.load]
  all_goals split <;> simp (config := {decide := true}) [CPU.reg,CPU.advance,CPU.put]

#print axioms guard_kept
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
