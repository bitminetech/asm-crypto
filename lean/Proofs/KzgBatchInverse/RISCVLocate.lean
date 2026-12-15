import Proofs.KzgBatchInverse.RISCVCapture
namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000


def addresses := [scalar (.slli 21 20 5) 4, scalar (.add 22 9 21) 4, scalar (.add 21 21 18) 2]
def retreat := [scalar (.addi 20 20 (-1)) 2]
def savePrefix := span 33 8
def testForward := span 41 8
def testBack := span 71 8

theorem locate_bytes : forwardBody = addresses ++ savePrefix ++ testForward ∧
    lookup = retreat ++ addresses ++ testBack := by decide +kernel

theorem retreat_effect (s : CPU) :
    execute retreat s = (s.put 20 (s.reg 20#5 - 1#64)).advance 2 := by
  simp (config := {decide := true}) [retreat,execute,scalar,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,BitVec.sub_eq_add_neg,CPU.put,CPU.advance]

def located (s : CPU) :=
  let offset := s.reg 20#5 <<< 5
  (((s.put 21 offset).put 22 (s.reg 9#5 + offset)).put 21 (offset + s.reg 18#5)).advance 10

theorem address_effect (s : CPU) : execute addresses s = located s := by
  simp (config := {decide := true}) [addresses,located,execute,scalar,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.RISCV64
