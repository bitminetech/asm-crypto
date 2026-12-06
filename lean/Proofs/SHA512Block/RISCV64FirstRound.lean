import Proofs.SHA512Block.RISCV64FirstRoundCode
import Proofs.SHA512Block.RoundAlgebra

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)
open Crypto.Reference.SHA512Block (State Word round bigSigma0 bigSigma1 choose majority)
open Crypto.SHA512Block (rotateRight_or choose_xor majority_xor)

def workingState (s : CPU) : State :=
  ⟨s.reg 8, s.reg 9, s.reg 18, s.reg 19, s.reg 20, s.reg 21, s.reg 22, s.reg 23⟩

/-- The next macro rotates the eight working-register roles by one. -/
def rotatedState (s : State) : State := ⟨s.h, s.a, s.b, s.c, s.d, s.e, s.f, s.g⟩

def currentConstant (s : CPU) : Word := s.mem.read64 (s.reg 24)
def currentMessage (s : CPU) : Word := s.mem.read64 (s.reg 25)

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem words_state (s : CPU) :
    workingState (execute roundWords s) =
      { workingState s with h := (workingState s).h + currentConstant s + currentMessage s } := by
  simp (config := {decide := true}) only [
    execute, List.foldl_cons, List.foldl_nil, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_put,
    Crypto.RISCV64.memory_advance, BitVec.add_zero, workingState, currentMessage, currentConstant,
    ↓reduceIte, roundWords]

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem sigma1_state (s : CPU) :
    workingState (execute roundSigma1 s) =
      { workingState s with h := (workingState s).h + bigSigma1 (workingState s).e } := by
  simp (config := {decide := true}) only [
    execute, List.foldl_cons, List.foldl_nil, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_put,
    Crypto.RISCV64.memory_advance, BitVec.add_zero, workingState, currentMessage, currentConstant,
    ↓reduceIte, roundSigma1, bigSigma1,
    rotateRight_or _ 14 (by decide), rotateRight_or _ 18 (by decide),
    rotateRight_or _ 41 (by decide)]
  rfl

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem choice_state (s : CPU) :
    let a := workingState s
    let h := a.h + choose a.e a.f a.g
    workingState (execute roundChoose s) = { a with h, d := a.d + h } := by
  simp (config := {decide := true}) only [
    execute, List.foldl_cons, List.foldl_nil, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_put,
    Crypto.RISCV64.memory_advance, BitVec.add_zero, workingState, currentMessage, currentConstant,
    ↓reduceIte, roundChoose, choose_xor]

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem sigma0_state (s : CPU) :
    workingState (execute roundSigma0 s) =
      { workingState s with h := (workingState s).h + bigSigma0 (workingState s).a } := by
  simp (config := {decide := true}) only [
    execute, List.foldl_cons, List.foldl_nil, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_put,
    Crypto.RISCV64.memory_advance, BitVec.add_zero, workingState, currentMessage, currentConstant,
    ↓reduceIte, roundSigma0, bigSigma0,
    rotateRight_or _ 28 (by decide), rotateRight_or _ 34 (by decide),
    rotateRight_or _ 39 (by decide)]
  rfl

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem majority_state (s : CPU) :
    let a := workingState s
    workingState (execute roundMajority s) = { a with h := a.h + majority a.a a.b a.c } := by
  simp (config := {decide := true}) only [
    execute, List.foldl_cons, List.foldl_nil, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_put,
    Crypto.RISCV64.memory_advance, BitVec.add_zero, workingState, currentMessage, currentConstant,
    ↓reduceIte, roundMajority, majority_xor]

theorem firstRound_state (s : CPU) :
    rotatedState (workingState (execute firstRound s)) =
      round (currentMessage s) (currentConstant s) (workingState s) := by
  simp only [firstRound, execute_append, majority_state, sigma0_state, choice_state, sigma1_state,
    words_state, rotatedState, round]
  congr 1 <;> ac_rfl

end Crypto.SHA512Block.RISCV64
