import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowLaunch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.BlsXmd.RISCV64 (mov ins li lift add)
open Crypto.Poly1305.RISCV64 (Op execute)

theorem preserved (r : Rows) (s : CPU) :
    Arrays.Keep s (execute (args r) s) := by
  cases r <;> simp (config := {decide := true}) [execute,args,Arrays.Keep,add,mov,li,
    ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

theorem entered_keep (s : CPU) (r : Rows) (base : BitVec 64) :
    Arrays.Keep s (Calls.entered (call r) base s) := by
  simp (config := {decide := true}) [Arrays.Keep,Calls.entered,CPU.put,CPU.reg]

#print axioms preserved
#print axioms entered_keep
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
