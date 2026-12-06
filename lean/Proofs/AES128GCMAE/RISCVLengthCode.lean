import Proofs.AES128GCMAE.RISCVHashArgs
import Proofs.AES128GHASH.RISCV64.FinishReplay

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open AES128GHASH.RV64 (storeOctets)

def lengthValues : List Op :=
  [scalar (.load .double 29 20 16) 4, scalar (.slli 5 29 3) 4,
    scalar (.slli 6 22 3) 4, scalar (.addi 7 2 784) 4]

def associatedLengthCode : List Op := storeOctets 5 7 31 0 8
def ciphertextLengthCode : List Op := storeOctets 6 7 31 8 8

def lengthArgs : List Op :=
  [scalar (.addi 28 0 16) 2, scalar (.add 12 0 7) 2, scalar (.add 13 0 28) 2,
    scalar (.addi 10 2 768) 2, scalar (.addi 11 2 704) 2, jal 0x1314]

set_option maxRecDepth 11000 in
theorem rv_length_code : checkFragment 0x102 lengthValues = true ∧
    checkFragment 0x112 associatedLengthCode = true ∧ checkFragment 0x152 ciphertextLengthCode = true ∧
    checkFragment 0x192 lengthArgs = true := by decide +kernel

structure LengthValues (s out : CPU) : Prop where
  pc : out.pc = s.pc + 16#64
  associated : out.reg 5#5 = (s.mem.read64 (s.reg 20#5 + 16#64)) <<< 3
  ciphertext : out.reg 6#5 = s.reg 22#5 <<< 3
  address : out.reg 7#5 = s.reg 2#5 + 784#64
  memory : out.mem = s.mem

attribute [local irreducible] Arm64.Memory.read64

set_option maxRecDepth 11000 in
theorem length_values_effect (s : CPU) : LengthValues s (runDecoded lengthValues s) := by
  simp only [lengthValues, runDecoded, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance,
    if_false, if_true, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

set_option maxRecDepth 11000 in
theorem length_args_effect (s : CPU) : HashArguments s (runDecoded lengthArgs s) (s.reg 7#5) 16#64 0x131e 14 := by
  simp only [lengthArgs, runDecoded, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [scalar, jal, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, if_false, if_true, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem keeps_length_register (s : CPU) (r : Reg) (h : r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 29#5) :
    (runDecoded lengthValues s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op hit
  simp only [lengthValues, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  exacts [fun eq => h.2.2.2 (Option.some.inj eq).symm, fun eq => h.1 (Option.some.inj eq).symm,
    fun eq => h.2.1 (Option.some.inj eq).symm, fun eq => h.2.2.1 (Option.some.inj eq).symm]

theorem keeps_octet_register (s : CPU) (source : Reg) (off : Addr) (n : Nat) (r : Reg) (h : r ≠ 31#5) :
    (runDecoded (storeOctets source 7 31 off n) s).reg r = s.reg r := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [storeOctets, Crypto.AES128CTR.RISCV64.run_append, ← ih s]
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    intro op hit
    simp only [AES128GHASH.RV64.storeOctetCode, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact fun eq => h (Option.some.inj eq).symm
    · exact fun eq => by cases eq

end Crypto.AES128GCMAE.RISCV64
