import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCountPlan

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


theorem held (kind : Kind) (p : Placement) (base : BitVec 64) (s : CPU) :
    Tail.Held s (launch kind p base s) := by
  apply PointFront.savedHeld
  cases kind <;> simp (config := {decide := true}) [launch,Calls.entered,execute,ops,
    mov,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg]


#print axioms held
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup
