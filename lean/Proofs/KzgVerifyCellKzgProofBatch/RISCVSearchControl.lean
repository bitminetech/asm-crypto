import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchOps
import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayStrides

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search.Block

open Crypto.RISCV64 (CPU Instruction Width Branch)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def addr (s : CPU) := s.reg 2 + 96#64
def index (s : CPU) := s.mem.read64 (addr s)
def count (s : CPU) := s.mem.read64 (s.reg 2 + 88#64)

def cursor (s : CPU) := s.reg 17
def row (s : CPU) := s.reg 25
def out (p : Part) (s : CPU) := execute (ops p) s

theorem test_effect (s : CPU) :
    let t := out .test s
    t.pc = s.pc + (if (index s).toNat < (count s).toNat then 8#64 else 64#64) ∧
    Arrays.Keep s t ∧ t.mem = s.mem ∧ cursor t = index s ∧ second t = second s ∧ row t = row s := by
  simp (config := {decide := true}) [out,ops,load,row,cursor,second,Arrays.Keep,index,count,addr,execute,
    Branch.taken,BitVec.ult,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]
  split <;> split <;> simp_all
  all_goals omega

#print axioms test_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search.Block
