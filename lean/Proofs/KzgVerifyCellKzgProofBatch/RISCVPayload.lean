import Proofs.KzgVerifyCellKzgProofBatch.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Payload

open Crypto.KzgVerifyCellKzgProofBatch.Image
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (ld mov ins lift)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

def pointer (r : BitVec 5) := [ld 5 r 8,ins (.add r r 5) 2]

def ops := [ins (.addi 11 19 16)] ++ pointer 18 ++ pointer 19 ++ pointer 20 ++ pointer 21 ++
  [mov 10 19]

theorem image :
    byteLength (riscvInstructions.take 33) = 88 ∧
    ((riscvInstructions.drop 33).take 10).mapM decodeChunk =
      some (ops.map Crypto.AES128CTR.RISCV64.Op.core) := by
  decide +kernel

theorem effect (s : CPU) :
    let t := execute ops s
    t.pc = s.pc + 30#64 ∧ t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 + s.mem.read64 (s.reg 18 + 8#64) ∧
    t.reg 19 = s.reg 19 + s.mem.read64 (s.reg 19 + 8#64) ∧
    t.reg 20 = s.reg 20 + s.mem.read64 (s.reg 20 + 8#64) ∧
    t.reg 21 = s.reg 21 + s.mem.read64 (s.reg 21 + 8#64) ∧
    t.reg 22 = s.reg 22 ∧
    t.reg 23 = s.reg 23 ∧
    t.reg 24 = s.reg 24 ∧
    t.reg 10 = t.reg 19 ∧
    t.reg 11 = s.reg 19 + 16 := by
  simp (config := {decide := true}) [ops,pointer,execute,ld,mov,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms image
#print axioms effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Payload
