import Proofs.KzgVerifyCellKzgProofBatch.RISCVClearSetup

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

theorem setup_trace (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (code .setup) s = observations (code .setup) t := by
  simp (config := {decide := true}) [CPU.reg] at sp
  simp (config := {decide := true}) [observations,code,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,sp]

theorem tick_trace (s t : CPU) (pc : s.pc = t.pc) (p : ptr s = ptr t) :
    observations (code .iter) s = observations (code .iter) t := by
  simp (config := {decide := true}) [ptr,CPU.reg] at p
  simp (config := {decide := true}) [observations,code,ins,lift,add,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.write,CPU.put,CPU.reg,pc,p]

#print axioms setup_trace
#print axioms tick_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Clear
