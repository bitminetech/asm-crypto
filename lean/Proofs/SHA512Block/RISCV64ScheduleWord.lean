import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64GroupFrame

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open Crypto.Reference.SHA512Block (smallSigma0 smallSigma1)
open Crypto.SHA512Block (rotateRight_or)

def scheduleSigma1 : List Op := [
  scalar (.load .double 5 25 (-0x10#64)) 4,
  scalar (.srli 6 5 0x13#6) 4,
  scalar (.slli 7 5 0x2d#6) 4,
  scalar (.or 6 6 7) 4,
  scalar (.srli 29 5 0x3d#6) 4,
  scalar (.slli 7 5 0x3#6) 4,
  scalar (.or 29 29 7) 4,
  scalar (.xor 6 6 29) 4,
  scalar (.srli 29 5 0x6#6) 4,
  scalar (.xor 6 6 29) 4
]

def scheduleSigma0 : List Op := [
  scalar (.load .double 5 25 (-0x78#64)) 4,
  scalar (.srli 30 5 0x1#6) 4,
  scalar (.slli 7 5 0x3f#6) 4,
  scalar (.or 30 30 7) 4,
  scalar (.srli 29 5 0x8#6) 4,
  scalar (.slli 7 5 0x38#6) 4,
  scalar (.or 29 29 7) 4,
  scalar (.xor 30 30 29) 4,
  scalar (.srli 29 5 0x7#6) 4,
  scalar (.xor 30 30 29) 4
]

def scheduleCombine : List Op := [
  scalar (.add 6 6 30) 2,
  scalar (.load .double 5 25 (-0x38#64)) 4,
  scalar (.add 6 6 5) 2,
  scalar (.load .double 5 25 (-0x80#64)) 4,
  scalar (.add 6 6 5) 2,
  scalar (.store .double 6 25 0x0#64) 4
]

def scheduleWordCode := scheduleSigma1 ++ scheduleSigma0 ++ scheduleCombine

set_option maxRecDepth 8192 in
theorem scheduleWord_decodes :
    (((Crypto.SHA512Blocks.Image.RISCV64.drop 31).take 26).mapM decodeChunk) =
      some scheduleWordCode := by decide +kernel

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem sigma1_value (s : CPU) :
    let out := execute scheduleSigma1 s
    out.reg 6#5 = smallSigma1 (s.mem.read64 (s.reg 25#5 - 16#64)) ∧ out.mem = s.mem := by
  simp (config := {decide := true}) only [scheduleSigma1, execute, List.foldl_cons, List.foldl_nil,
    scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, ↓reduceIte, smallSigma1,
    rotateRight_or _ 19 (by decide), rotateRight_or _ 61 (by decide), BitVec.sub_eq_add_neg]
  exact ⟨rfl, True.intro⟩

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem sigma0_value (s : CPU) :
    let out := execute scheduleSigma0 s
    out.reg 30#5 = smallSigma0 (s.mem.read64 (s.reg 25#5 - 120#64)) ∧ out.mem = s.mem := by
  simp (config := {decide := true}) only [scheduleSigma0, execute, List.foldl_cons, List.foldl_nil,
    scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, ↓reduceIte, smallSigma0,
    rotateRight_or _ 1 (by decide), rotateRight_or _ 8 (by decide), BitVec.sub_eq_add_neg]
  exact ⟨rfl, True.intro⟩

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem store_word (s : CPU) :
    (execute scheduleCombine s).mem =
      s.mem.write64 (s.reg 25#5)
        (s.reg 6#5 + s.reg 30#5 + s.mem.read64 (s.reg 25#5 - 56#64) +
          s.mem.read64 (s.reg 25#5 - 128#64)) := by
  simp (config := {decide := true}) only [scheduleCombine, execute, List.foldl_cons, List.foldl_nil,
    scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, Width.store, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_write,
    ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_zero]
  rfl

private theorem scheduleSigma1_pointer (s : CPU) :
    (execute scheduleSigma1 s).reg 25#5 = s.reg 25#5 :=
  run_reg_kept _ _ _ (by decide +kernel)

private theorem scheduleSigma0_pointer (s : CPU) :
    (execute scheduleSigma0 s).reg 25#5 = s.reg 25#5 :=
  run_reg_kept _ _ _ (by decide +kernel)

private theorem scheduleSigma0_sigma1 (s : CPU) :
    (execute scheduleSigma0 s).reg 6#5 = s.reg 6#5 :=
  run_reg_kept _ _ _ (by decide +kernel)

attribute [local irreducible] scheduleSigma1 scheduleSigma0 scheduleCombine

set_option maxRecDepth 4096 in
theorem scheduleWord_effect (s : CPU) :
    let p := s.reg 25#5
    (execute scheduleWordCode s).mem =
      s.mem.write64 p
        (smallSigma1 (s.mem.read64 (p - 16#64)) + s.mem.read64 (p - 56#64) +
          smallSigma0 (s.mem.read64 (p - 120#64)) + s.mem.read64 (p - 128#64)) := by
  simp only [scheduleWordCode, execute_append, store_word]
  rw [scheduleSigma0_pointer, scheduleSigma1_pointer, scheduleSigma0_sigma1]
  rw [(sigma0_value _).1, (sigma1_value _).1, (sigma0_value _).2, (sigma1_value _).2,
    scheduleSigma1_pointer]
  congr 1 <;> ac_rfl

end Crypto.SHA512Block.RISCV64
