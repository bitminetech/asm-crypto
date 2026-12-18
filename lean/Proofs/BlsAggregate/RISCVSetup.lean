import Proofs.BlsAggregate.RISCVStoreOne
import Proofs.BlsAggregate.RISCVZero

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)
open Crypto.BlsG1Uncompress.RISCV64 (zeroCycle)

def firstSignature := scalar (.add 19 19 9) 2

theorem setup_units :
    beginX = firstSignature :: OneSite.infinityX.setup ∧
    copyX = copyLoop ∧ padX = zeroSetup .infinityX ∧ clearX = zeroCycle ∧
    beginY = OneSite.infinityY.setup ∧ copyY = copyLoop ∧
    padY = zeroSetup .infinityYZ ∧ clearY = zeroCycle ∧
    selectBuffers = [scalar (.add 21 0 2) 2, scalar (.addi 22 2 576) 4] := by decide +kernel

theorem first_effect (s : CPU) :
    let t := execute [firstSignature] s
    t.reg 19 = s.reg 19 + s.reg 9 ∧ t.reg 20 = s.reg 20 ∧ t.reg 18 = s.reg 18 ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧ t.pc = s.pc + 2#64 := by
  simp (config := {decide := true}) [firstSignature,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.reg,CPU.advance,CPU.put]

theorem select_effect (s : CPU) :
    let t := execute selectBuffers s
    t.reg 21 = s.reg 2 ∧ t.reg 22 = s.reg 2 + 576#64 ∧
    t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 20 ∧ t.reg 18 = s.reg 18 ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧ t.pc = s.pc + 6#64 := by
  have sel := setup_units.2.2.2.2.2.2.2.2
  simp (config := {decide := true}) [sel,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]

#print axioms setup_units
#print axioms first_effect
#print axioms select_effect

end Crypto.BlsAggregate.RISCV64
