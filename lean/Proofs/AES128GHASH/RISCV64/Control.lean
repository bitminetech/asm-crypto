import Proofs.AES128GHASH.RISCV64.Inner

open AES128GHASH.Image

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def emptyGate : List Op := [scalar (.branch .eq 13 0 288#64) 4]
def fullGate : List Op := [scalar (.addi 5 0 16) 2, scalar (.branch .geu 13 5 36#64) 4]
def reductionSetup : List Op := [scalar (.addi 9 0 (-31#64)) 2, scalar (.slli 9 9 56) 2]
def saveProduct : List Op := [scalar (.add 14 0 6) 2, scalar (.add 15 0 7) 2, scalar (.jump (-286#64)) 2]

def count (s : CPU) := s.reg 13#5

theorem outer_fragments_decode :
    ((riscv64.filter fun (off, _) => 0x12e ≤ off && off < 0x132).map Prod.snd).mapM decodeChunk =
      some reductionSetup ∧
    ((riscv64.filter fun (off, _) => 0x132 ≤ off && off < 0x136).map Prod.snd).mapM decodeChunk =
      some emptyGate ∧
    ((riscv64.filter fun (off, _) => 0x136 ≤ off && off < 0x13c).map Prod.snd).mapM decodeChunk =
      some fullGate ∧
    ((riscv64.filter fun (off, _) => 0x24c ≤ off && off < 0x252).map Prod.snd).mapM decodeChunk =
      some saveProduct := by decide +kernel

theorem empty_gate_effect (s : CPU) :
    runDecoded emptyGate s =
      { s with pc := if count s = 0#64 then s.pc + 288#64 else s.pc + 4#64 } := by
  have z : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases empty : s.reg 13#5 = 0#64 <;>
    simp [emptyGate, scalar, runDecoded, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance, count, empty, z]

theorem full_gate_effect (s : CPU) :
    runDecoded fullGate s =
      { s.put 5#5 16#64 with pc := if 16 ≤ (count s).toNat then s.pc + 38#64 else s.pc + 6#64 } := by
  have z : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases full : 16 ≤ (s.reg 13#5).toNat <;>
    simp (config := {decide := true}) [fullGate, scalar, runDecoded, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, count, full, z,
      BitVec.ult_eq_decide, BitVec.add_assoc] <;>
    simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc]

theorem reduction_effect (s : CPU) :
    runDecoded reductionSetup s = { s.put 9#5 0xe100000000000000#64 with pc := s.pc + 4#64 } := by
  have z : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [z, reductionSetup, scalar, runDecoded, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step] <;>
    simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc]

theorem save_effect (s : CPU) :
    runDecoded saveProduct s = { (s.put 14#5 (s.reg 6#5)).put 15#5 (s.reg 7#5) with pc := s.pc - 282#64 } := by
  have z : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [z, saveProduct, scalar, runDecoded, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

#print axioms outer_fragments_decode
end AES128GHASH.RV64
