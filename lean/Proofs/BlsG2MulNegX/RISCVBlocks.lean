import Proofs.BlsG2MulNegX.RISCVLinked
import Proofs.RISCV64.Generated.SailBlsG2MulNegXDecode
import Proofs.BlsG2Mul.RISCVStandardSailRetire

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute valid)
open Crypto.BlsG2MulNegXImage
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def saved : List (Reg × Nat) := [(1,0),(9,16),(18,24),(19,32),(20,40),(21,48),(22,56),
  (23,64),(24,72),(25,80),(26,88),(27,96)]
def enter : List Op := scalar (.addi 2 2 (-112#64)) 2 ::
  saved.map (fun x => scalar (.store .double x.1 2 (BitVec.ofNat 64 x.2)) 2)
def arguments : List Op := [scalar (.add 9 0 11) 2,scalar (.add 18 0 12) 2,
  scalar (.auipc 11 28672) 4,scalar (.addi 11 11 530) 4,scalar (.add 12 0 9) 2]
def middle : List Op := [scalar (.add 10 0 9) 2,scalar (.add 11 0 18) 2]
def leave : List Op := saved.map (fun x => scalar (.load .double x.1 2 (BitVec.ofNat 64 x.2)) 2) ++
  [scalar (.addi 2 2 112) 2,scalar .ret 2]
def jump (offset : Nat) (delta : Int) : Op := .core (.core (.core (.core (.jal 1 (BitVec.ofInt 64 (delta-offset))))))
def mulJump := jump 40 riscvMulDelta
def negJump := jump 48 riscvNegDelta

theorem complete_partition : riscvInstructions.mapM decodeChunk =
    some (enter ++ arguments ++ [mulJump] ++ middle ++ [negJump] ++ leave) := by decide +kernel

theorem wrapper_valid : (riscvInstructions.all fun c => (decodeChunk c).any valid) = true := by decide +kernel

theorem args_effect (s : CPU) :
    let t := execute arguments s
    t.reg 9#5 = s.reg 11#5 ∧ t.reg 18#5 = s.reg 12#5 ∧ t.reg 10#5 = s.reg 10#5 ∧
    t.reg 11#5 = s.pc+29206#64 ∧ t.reg 12#5 = s.reg 11#5 ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.mem = s.mem ∧ t.pc = s.pc + 14#64 := by
  simp (config := {decide := true}) [arguments,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put,Crypto.RISCV64.CPU.advance,Crypto.RISCV64.CPU.reg,BitVec.add_assoc]

#print axioms complete_partition
#print axioms args_effect
end Crypto.BlsG2MulNegX.RISCV64
