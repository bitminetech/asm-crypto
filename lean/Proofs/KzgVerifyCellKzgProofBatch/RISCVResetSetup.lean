import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetLoop

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {c : Context} {s t : CPU} {q : Address} {n : Nat}

open Clear (ptr left)
open Crypto.BlsXmd.RISCV64 (mov)

def setup (s : CPU) := execute (code .setup) s

theorem setup_effect (s : CPU) :
    Arrays.Keep s (setup s) ∧ (setup s).mem = s.mem ∧
    ptr (setup s) = s.reg 22 + 262240#64 ∧ left (setup s) = 2048#64 ∧
    (setup s).reg 26 = s.reg 22 + 262240#64 ∧ (setup s).pc = s.pc + 18#64 := by
  simp (config := {decide := true}) [setup,code,execute,ins,lift,li,add,mov,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.write,CPU.advance,Arrays.Keep,left,ptr,BitVec.add_assoc]

theorem setup_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .setup) s = observations (code .setup) t := by
  simp (config := {decide := true}) [observations,code,ins,lift,li,add,mov,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,pc]

#print axioms setup_effect
#print axioms setup_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
