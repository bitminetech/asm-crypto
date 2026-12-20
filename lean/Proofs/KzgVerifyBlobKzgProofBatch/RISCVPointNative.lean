import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaPointStage

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

theorem saved (kind : Kind) (p : Placement) (base : BitVec 64) (s : CPU) :
    (launch kind p base s).reg 9 = s.reg 9 ∧
    (launch kind p base s).reg 18 = s.reg 18 ∧
    (launch kind p base s).reg 19 = s.reg 19 ∧
    (launch kind p base s).reg 20 = s.reg 20 ∧
    (launch kind p base s).reg 21 = s.reg 21 ∧
    (launch kind p base s).reg 22 = s.reg 22 ∧
    (launch kind p base s).reg 23 = s.reg 23 ∧
    (launch kind p base s).reg 25 = s.reg 25 ∧
    (launch kind p base s).reg 26 = s.reg 26 ∧
    (launch kind p base s).reg 27 = s.reg 27 ∧
    (launch kind p base s).reg 8 = s.reg 8 ∧
    (launch kind p base s).reg 24 = s.reg 24 := by
  cases kind <;> simp (config := {decide := true}) [launch,Calls.entered,execute,ops,
    li,mov,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg]

#print axioms saved
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup
