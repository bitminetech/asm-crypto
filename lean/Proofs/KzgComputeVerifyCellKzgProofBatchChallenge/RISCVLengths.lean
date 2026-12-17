import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCapacity

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Branch Instruction reg_advance reg_put)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

def lengthState (s : CPU) (value : BitVec 64) (bad : Nat) :=
  (s.put 5 value).advance (if value = s.reg 25 then 8 else bad)

theorem matchA_effect (s : CPU) :
    run ((sizeA.drop 1) ++ matchA) s =
      lengthState s (s.mem.read64 (s.reg 19 + 16#64)) 380 := by
  rw [sizeA_bytes,matchA_bytes]
  simp (config := {decide := true}) [sizeAOps,matchAOps,lengthState,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Branch.taken,Crypto.RISCV64.Width.load,
    reg_advance,reg_put]
  split <;> simp_all [CPU.advance,CPU.put,BitVec.add_assoc]

theorem matchB_effect (s : CPU) :
    run (sizeB ++ matchB) s =
      lengthState s (s.mem.read64 (s.reg 20 + 16#64)) 372 := by
  rw [sizeB_bytes,matchB_bytes]
  simp (config := {decide := true}) [sizeBOps,matchBOps,lengthState,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Branch.taken,Crypto.RISCV64.Width.load,
    reg_advance,reg_put]
  split <;> simp_all [CPU.advance,CPU.put,BitVec.add_assoc]

theorem matchC_effect (s : CPU) :
    run (sizeC ++ matchC) s =
      lengthState s (s.mem.read64 (s.reg 21 + 16#64)) 364 := by
  rw [sizeC_bytes,matchC_bytes]
  simp (config := {decide := true}) [sizeCOps,matchCOps,lengthState,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Branch.taken,Crypto.RISCV64.Width.load,
    reg_advance,reg_put]
  split <;> simp_all [CPU.advance,CPU.put,BitVec.add_assoc]

#print axioms matchA_effect
#print axioms matchB_effect
#print axioms matchC_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
