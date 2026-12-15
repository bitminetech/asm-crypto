import Proofs.KzgBatchInverse.RISCVLocate
import Proofs.KzgBatchInverse.RISCVSetup
import Proofs.KzgBatchInverse.Zero

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def reduceInput := [
  scalar (.load .double 5 21 0) 4, scalar (.load .double 6 21 8) 4, scalar (.or 5 5 6) 4,
  scalar (.load .double 6 21 16) 4, scalar (.or 5 5 6) 4,
  scalar (.load .double 6 21 24) 4, scalar (.or 5 5 6) 4]

def branchZero := [scalar (.branch .eq 5 0 30) 4]
def branchNonzero := [scalar (.branch .ne 5 0 22) 4]

theorem test_bytes : testForward = reduceInput ++ branchZero ∧
    testBack = reduceInput ++ branchNonzero := by decide +kernel

def reduced (s : CPU) :=
  ((s.put 6 (s.mem.read64 (s.reg 21#5 + 24#64))).put 5
    (combined s.mem (s.reg 21#5))).advance 28

theorem reduce_effect (s : CPU) : execute reduceInput s = reduced s := by
  simp (config := {decide := true}) [reduced,combined,reduceInput,execute,scalar,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.load,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]
  apply Vector.ext
  intro i hi
  by_cases h : 5 = i <;> by_cases g : 6 = i <;> simp_all [Vector.getElem_set]

theorem branch_effect (s : CPU) :
    execute branchZero s = s.advance (if s.reg 5#5 = 0#64 then 30 else 4) ∧
    execute branchNonzero s = s.advance (if s.reg 5#5 = 0#64 then 4 else 22) := by
  constructor <;>
    simp (config := {decide := true}) [branchZero,branchNonzero,execute,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
      CPU.advance,CPU.reg] <;> split <;> simp_all

theorem test_effect (s : CPU) :
    execute testForward s = (reduced s).advance (if residue s.mem (s.reg 21#5) = 0 then 30 else 4) ∧
    execute testBack s = (reduced s).advance (if residue s.mem (s.reg 21#5) = 0 then 4 else 22) := by
  have reg : (reduced s).reg 5#5 = combined s.mem (s.reg 21#5) := by
    simp (config := {decide := true}) [reduced,CPU.reg,CPU.advance,CPU.put]
  rw [test_bytes.1,test_bytes.2,append_ops,append_ops,reduce_effect,
    (branch_effect _).1,(branch_effect _).2,reg]
  simp only [combined_zero, and_self]

end Crypto.Kzg.BatchInverse.RISCV64
