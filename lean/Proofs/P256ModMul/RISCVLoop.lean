import Proofs.P256ModMul.RISCVRound

namespace Crypto.P256.ModMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.Kzg.FrMul (pack)

def offsets : List Addr := [0, 8, 16, 24]

def roundSequence (offsets : List Addr) : List Op := offsets.flatMap round

def readDigits (s : CPU) (offsets : List Addr) : List Nat := offsets.map fun off => (digit s off).toNat

def transition (s : CPU) : Nat → Nat → Nat :=
  step (pack (constantsWords s)) (constantWord s 32).toNat (pack (inputWords s))

structure RoundFrame (s out : CPU) : Prop where
  memory : out.mem = s.mem
  registers : ∀ r ∈ roundSaved, out.reg r = s.reg r

theorem RoundFrame.trans {s mid out : CPU} (first : RoundFrame s mid)
    (rest : RoundFrame mid out) : RoundFrame s out :=
  ⟨rest.memory.trans first.memory, fun r kept =>
    (rest.registers r kept).trans (first.registers r kept)⟩

theorem RoundFrame.inputs {s out : CPU} (frame : RoundFrame s out) :
    inputWords out = inputWords s := by
  simp only [inputWords, frame.registers 14 (by decide), frame.registers 15 (by decide),
    frame.registers 16 (by decide), frame.registers 17 (by decide)]

theorem RoundFrame.constants {s out : CPU} (frame : RoundFrame s out) : constantWord out = constantWord s := by
  funext off
  simp only [constantWord, frame.memory, frame.registers 13 (by decide)]

theorem RoundFrame.digits {s out : CPU} (frame : RoundFrame s out)
    (offsets : List Addr) : readDigits out offsets = readDigits s offsets := by
  simp only [readDigits, digit, frame.memory, frame.registers 12 (by decide)]

private theorem RoundFrame.transition {s out : CPU} (frame : RoundFrame s out) :
    transition out = transition s := by
  simp only [Crypto.P256.ModMul.RISCV64.transition, constantsWords, frame.inputs, frame.constants]

private theorem execute_cons (s : CPU) (off : Addr) (rest : List Addr) :
    execute (roundSequence (off :: rest)) s = execute (roundSequence rest) (execute (round off) s) := by
  simp only [roundSequence, List.flatMap_cons, execute, List.foldl_append]

private theorem execute_nil (s : CPU) : execute (roundSequence []) s = s := rfl

attribute [local irreducible] execute round

theorem rounds_numeric (s : CPU) (offsets : List Addr) :
    let out := execute (roundSequence offsets) s
    pack (shiftedWords out) = (readDigits s offsets).foldl (transition s) (pack (shiftedWords s)) ∧
      RoundFrame s out := by
  induction offsets generalizing s with
  | nil => simp only [execute_nil, readDigits, List.map_nil, List.foldl_nil, true_and]
           exact ⟨rfl, fun _ _ => rfl⟩
  | cons off tail ih =>
    let mid := execute (round off) s
    obtain ⟨result, memory, kept⟩ := round_numeric s off
    have frame : RoundFrame s mid := ⟨memory, kept⟩
    obtain ⟨fold, rest⟩ := ih mid
    rw [frame.digits, frame.transition, result] at fold
    simp only [execute_cons, readDigits, List.map_cons, List.foldl_cons]
    exact ⟨fold, frame.trans rest⟩

end Crypto.P256.ModMul.RISCV64
