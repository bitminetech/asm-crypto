import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearCall

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.RISCV64 (Width)

theorem same_trace (l : Linear) (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (ptr : buffer s = buffer t) : log l s = log l t := by
  simp [buffer,CPU.reg] at sp ptr
  rw [sp] at ptr
  cases l <;> simp (config := {decide := true}) [log,ops,fetch,store,arrange,add,li,ins,lift,mov,
    observations,Crypto.AES128CTR.RISCV64.Op.accesses,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,pc,sp,ptr]

#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs
