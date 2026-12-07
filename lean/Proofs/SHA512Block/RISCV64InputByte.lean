import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64FirstRoundCode
import EthLib.Base.Proofs.ByteOrder
import Std.Tactic.BVDecide

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open EthLib.Base.ByteOrder (ofBE ofBE_append_singleton)

def absorbByteCode : List Op :=
  [scalar (.load .byte 6 11 0#64) 4, scalar (.slli 5 5 8#6) 2,
    scalar (.or 5 5 6) 4, scalar (.addi 11 11 1#64) 2, scalar (.addi 29 29 (-1#64)) 2]

set_option maxRecDepth 8192 in
theorem absorbByte_decodes :
    (((Crypto.SHA512Blocks.Image.RISCV64.drop 20).take 5).mapM decodeChunk) =
      some absorbByteCode := by decide +kernel

def appendByte (acc : BitVec 64) (byte : BitVec 8) : BitVec 64 :=
  (acc <<< (8 : Nat)) ||| byte.zeroExtend 64

private theorem appendByte_add (acc : BitVec 64) (byte : BitVec 8) :
    appendByte acc byte = (acc <<< (8 : Nat)) + byte.zeroExtend 64 := by
  unfold appendByte
  symm
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  by_cases small : i < 8
  · simp [small]
  · have high : byte.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [high, BitVec.zeroExtend_eq_setWidth]

theorem appendByte_code (earlier : List UInt8) (byte : UInt8) :
    appendByte (BitVec.ofNat 64 (ofBE earlier)) byte.toBitVec =
      BitVec.ofNat 64 (ofBE (earlier ++ [byte])) := by
  rw [appendByte_add, ofBE_append_singleton, BitVec.ofNat_add, BitVec.ofNat_mul,
    ← BitVec.mul_twoPow_eq_shiftLeft]
  rw [show BitVec.twoPow 64 8 = 256#64 from rfl, BitVec.mul_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
theorem absorbByte_effect (s : CPU) :
    let out := execute absorbByteCode s
    out.reg 5#5 = appendByte (s.reg 5#5) (s.mem.read8 (s.reg 11#5)) ∧
      out.reg 11#5 = s.reg 11#5 + 1#64 ∧
      out.reg 29#5 = s.reg 29#5 - 1#64 ∧ out.mem = s.mem ∧ out.pc = s.pc + 14#64 := by
  simp (config := {decide := true}) only [absorbByteCode, execute, List.foldl_cons,
    List.foldl_nil, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, ↓reduceIte, BitVec.add_zero,
    appendByte, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, True.intro, rfl⟩

end Crypto.SHA512Block.RISCV64
