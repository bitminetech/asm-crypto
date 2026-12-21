import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerEntry
import Proofs.KzgVerifyCellKzgProofBatch.PowerSeed
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedCopy

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift mov add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

def literal (base : Address) := base + 5696#64
def selectOps : List Op := [ins (.load .double 26 2 40) 2,ins (.auipc 29 4096),add 29 29 1022,
  add 29 29 40,mov 30 26,li 7 4]

theorem composition : code .seed = selectOps := rfl
theorem cycle : code .copy = VerifyBlobKzgProofBatch.RISCV64.Seed.cycleOps := rfl

theorem selected (s : CPU) (base : Address) (pc : s.pc = base + 536#64) :
    let t := execute selectOps s
    t.reg 29 = literal base ∧ t.reg 30 = s.mem.read64 (s.reg 2 + 40#64) ∧
    t.reg 26 = s.mem.read64 (s.reg 2 + 40#64) ∧ t.reg 7 = 4#64 ∧
    t.pc = base + 554#64 ∧ t.mem = s.mem ∧ Arrays.Keep s t := by
  simp (config := {decide := true}) [Arrays.Keep,execute,selectOps,ins,lift,li,mov,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,CPU.reg,Crypto.RISCV64.Width.load,pc,literal,BitVec.add_assoc]

#print axioms composition
#print axioms selected
#print axioms cycle
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
