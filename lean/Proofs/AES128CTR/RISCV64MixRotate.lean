import Proofs.AES128CTR.RISCV64MixShiftRows

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Keccak256 (byteLength)

private def scalar (op : Crypto.RISCV64.Op) : Op := .core (Crypto.Poly1305.RISCV64.scalar op 4)

def rotateOneCode : List Op :=
  [scalar (.srli 28 7 1), scalar (.and 28 28 18), scalar (.slli 29 7 3),
    scalar (.and 29 29 19), scalar (.or 28 28 29), scalar (.xor 7 7 28)]

def rotateTwoCode : List Op :=
  [scalar (.srli 29 7 2), scalar (.and 29 29 20), scalar (.slli 30 7 2),
    scalar (.and 30 30 21), scalar (.or 29 29 30), scalar (.xor 28 28 29)]

set_option maxRecDepth 8192 in
theorem mix_rotation_code_bound :
    byteLength ((mixInstructions.drop 1).take 107) = 0x14c ∧
    (((mixInstructions.drop 1).drop 107).take 12).mapM decodeChunk = some (rotateOneCode ++ rotateTwoCode) := by
  decide +kernel

def keptRotateRegister (r : Reg) : Prop := r ≠ 7#5 ∧ r ≠ 28#5 ∧ r ≠ 29#5 ∧ r ≠ 30#5

structure MixRotateRegisters (s out : CPU) : Prop where
  regs : ∀ r, keptRotateRegister r → out.reg r = s.reg r
  mem : out.mem = s.mem

theorem MixRotateRegisters.trans {a b c : CPU} (first : MixRotateRegisters a b) (second : MixRotateRegisters b c) :
    MixRotateRegisters a c :=
  ⟨fun r kept => (second.regs r kept).trans (first.regs r kept), second.mem.trans first.mem⟩

private theorem rotate_one_effect (s : CPU) (masks : MixMasks s) :
    let out := runDecoded rotateOneCode s
    out.reg 28#5 = rotateOne (s.reg 7#5) ∧ out.reg 7#5 = s.reg 7#5 ^^^ rotateOne (s.reg 7#5) ∧
    MixRotateRegisters s out ∧ out.pc = s.pc + 24#64 := by
  have low : s.reg 18#5 = 0x7777777777777777#64 := masks.values 7
  have high : s.reg 19#5 = 0x8888888888888888#64 := masks.values 8
  have frame (r : Reg) (other : keptRotateRegister r) : (runDecoded rotateOneCode s).reg r = s.reg r := by
    obtain ⟨a, b, c, _⟩ := other
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simp [rotateOneCode, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, a, b, c, zero]
  refine ⟨?_, ?_, ⟨frame, rfl⟩, ?_⟩
  all_goals simp (config := {decide := true}) [rotateOneCode, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.add_assoc, rotateOne, low, high]

private theorem rotate_two_effect (s : CPU) (masks : MixMasks s) :
    let out := runDecoded rotateTwoCode s
    out.reg 28#5 = s.reg 28#5 ^^^ rotateTwo (s.reg 7#5) ∧ out.reg 7#5 = s.reg 7#5 ∧
    MixRotateRegisters s out ∧ out.pc = s.pc + 24#64 := by
  have low : s.reg 20#5 = 0x3333333333333333#64 := masks.values 9
  have high : s.reg 21#5 = 0xcccccccccccccccc#64 := masks.values 10
  have frame (r : Reg) (other : keptRotateRegister r) : (runDecoded rotateTwoCode s).reg r = s.reg r := by
    obtain ⟨_, a, b, c⟩ := other
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simp [rotateTwoCode, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, a, b, c, zero]
  refine ⟨?_, ?_, ⟨frame, rfl⟩, ?_⟩
  all_goals simp (config := {decide := true}) [rotateTwoCode, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.add_assoc, rotateTwo, low, high]

def rotateColumns (s : CPU) : CPU := runDecoded (rotateOneCode ++ rotateTwoCode) s

theorem rotate_columns_effect (s : CPU) (masks : MixMasks s) :
    let difference := s.reg 7#5 ^^^ rotateOne (s.reg 7#5)
    let out := rotateColumns s
    out.reg 7#5 = difference ∧ out.reg 28#5 = rotateOne (s.reg 7#5) ^^^ rotateTwo difference ∧
    MixRotateRegisters s out ∧ out.pc = s.pc + 48#64 := by
  let first := runDecoded rotateOneCode s
  obtain ⟨u, t, frame, cursor⟩ := rotate_one_effect s masks
  have masks' : MixMasks first := by
    refine ⟨fun i => (frame.regs _ ?_).trans (masks.values i)⟩
    unfold keptRotateRegister
    fin_cases i <;> decide +kernel
  obtain ⟨result, kept, second, next⟩ := rotate_two_effect first masks'
  unfold rotateColumns
  rw [run_append]
  refine ⟨kept.trans t, ?_, frame.trans second, ?_⟩
  · rw [result, u, t]
  · rw [next, cursor, BitVec.add_assoc]
    rfl

end Crypto.AES128CTR.RISCV64
