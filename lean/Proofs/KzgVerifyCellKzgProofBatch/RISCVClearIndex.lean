import Proofs.KzgVerifyCellKzgProofBatch.RISCVClearLoop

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

def index (s : CPU) := execute (code .index) s

theorem index_effect (s : CPU) :
    Arrays.Keep s (index s) ∧ (index s).pc = s.pc + 2#64 ∧
    (index s).reg 25 = 0 ∧
    (index s).mem = s.mem := by
  simp (config := {decide := true}) [index,code,execute,li,ins,lift,Op.step,Arrays.Keep,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg]

theorem index_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .index) s = observations (code .index) t := by
  simp (config := {decide := true}) [code,observations,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,pc]

#print axioms index_effect
#print axioms index_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Clear
