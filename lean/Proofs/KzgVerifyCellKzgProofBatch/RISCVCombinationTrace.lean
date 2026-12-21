import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationFetch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.RISCV64 (Width)

theorem same_trace (k : Linear) (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (ptr : (match k with | .proofs => word s 80 | _ => s.reg 18) =
      (match k with | .proofs => word t 80 | _ => t.reg 18)) :
    observations (code k) s = observations (code k) t := by
  cases k <;> simp (config := {decide := true}) [word,CPU.reg] at sp ptr
  all_goals try rw [sp] at ptr
  all_goals simp (config := {decide := true}) [code,initial,fetch,add,li,ins,lift,mov,
    observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,pc,sp,ptr]

#print axioms same_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
