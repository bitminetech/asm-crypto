import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeRegisters

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

theorem preserves (eval : Bool) (p : Placement) (base : BitVec 64) (s : CPU) :
    Preserves s (launch eval p base s) := by
  cases eval <;> constructor <;> simp (config := {decide := true}) [launch,Calls.entered,
    execute,ops,CPU.write,add,li,mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.advance,CPU.reg,
    Crypto.RISCV64.Width.store]

theorem registers {s u : CPU}
    (h : ∀ i : Fin 13, u.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) : Preserves s u :=
  ⟨h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 10,h 11,h 12,h 1,h 9⟩

#print axioms registers
#print axioms preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
