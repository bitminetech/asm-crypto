import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVBounds

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 hiding run
open Crypto.Kzg.FrInverse.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def increment (s : CPU) (r : Reg) (back : Addr) :=
  { s.put r (s.reg r + 1#64) with pc := s.pc + back }

theorem startIndex_effect (s : CPU) :
    run startIndex s = (s.advance 2).put 6 0 := by
  rw [startIndex_bytes]
  simp (config := {decide := true}) [startIndexOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    show s.reg 0#5 = 0 from reg_zero s]

theorem startProof_effect (s : CPU) :
    run startProof s = (s.advance 2).put 26 0 := by
  rw [startProof_bytes]
  simp (config := {decide := true}) [startProofOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    show s.reg 0#5 = 0 from reg_zero s]

theorem startCell_effect (s : CPU) :
    run startCell s = (s.advance 2).put 26 0 := by
  rw [startCell_bytes]
  simp (config := {decide := true}) [startCellOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    show s.reg 0#5 = 0 from reg_zero s]

theorem commit_advance (s : CPU) :
    run (commitNext ++ commitBack) s = increment s 26 (-44#64) := by
  rw [commitNext_bytes,commitBack_bytes]
  simp (config := {decide := true}) [commitNextOps,commitBackOps,increment,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,BitVec.add_assoc]

theorem index_advance (s : CPU) :
    run (indexNext ++ indexBack) s = increment s 6 (-18#64) := by
  rw [indexNext_bytes,indexBack_bytes]
  simp (config := {decide := true}) [indexNextOps,indexBackOps,increment,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,BitVec.add_assoc]

theorem proof_advance (s : CPU) :
    run (proofNext ++ proofBack) s = increment s 26 (-26#64) := by
  rw [proofNext_bytes,proofBack_bytes]
  simp (config := {decide := true}) [proofNextOps,proofBackOps,increment,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,BitVec.add_assoc]

theorem cell_advance (s : CPU) :
    run (cellNext ++ cellBack) s = increment s 26 (-28#64) := by
  rw [cellNext_bytes,cellBack_bytes]
  simp (config := {decide := true}) [cellNextOps,cellBackOps,increment,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,BitVec.add_assoc]

#print axioms commit_advance
#print axioms index_advance
#print axioms proof_advance
#print axioms cell_advance
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
