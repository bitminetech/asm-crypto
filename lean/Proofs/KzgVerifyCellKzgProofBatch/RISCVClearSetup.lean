import Proofs.KzgVerifyCellKzgProofBatch.RISCVClearIter

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {c : Context} {s t : CPU} {q : Address} {n : Nat}

def setup (s : CPU) := execute (code .setup) s

theorem setup_effect (s : CPU) :
    Arrays.Keep s (setup s) ∧ (setup s).mem = s.mem ∧
    ptr (setup s) = Combination.word s 48 ∧ left (setup s) = Combination.word s 88 <<< 5 ∧
    (setup s).pc = if Combination.word s 88 <<< 5 = 0#64
      then s.pc + 18#64 else s.pc + 8#64 := by
  by_cases endAt : s.mem.read64 (s.regs[2] + 88#64) <<< 5 = 0#64
  all_goals simp (config := {decide := true}) [setup,code,execute,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,CPU.reg,CPU.put,Crypto.RISCV64.Width.load,
    CPU.advance,Arrays.Keep,left,ptr,Combination.word,BitVec.add_assoc,endAt]

#print axioms setup_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Clear
