import Proofs.P256ModMul.X86Round

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.Kzg.FrMul.X86_64 (inputWord limbWords)

def slots : List (Word × Nat) := [(0, 3), (8, 4), (16, 4), (24, 4)]

def roundSequence (slots : List (Word × Nat)) : List Instr := slots.flatMap fun p => round p.1 p.2

def readDigits (s : Cpu) (slots : List (Word × Nat)) : List Nat :=
  slots.map fun p => (inputWord s .rbx p.1).toNat

def transition (s : Cpu) : Nat → Nat → Nat :=
  step (pack (modulusWords s)) (inverseWord s).toNat (pack (leftWords s))

private theorem RoundFrame.transition {s t : Cpu} (frame : RoundFrame s t) : transition t = transition s := by
  simp only [Crypto.P256.ModMul.X86_64.transition, frame.left, frame.table, frame.inverse]

private theorem RoundFrame.digits {s t : Cpu} (frame : RoundFrame s t) (slots : List (Word × Nat)) :
    readDigits t slots = readDigits s slots := by
  simp only [readDigits, frame.input]

private theorem execute_cons (s : Cpu) (p : Word × Nat) (rest : List (Word × Nat)) :
    execute (roundSequence (p :: rest)) s = execute (roundSequence rest) (execute (round p.1 p.2) s) := by
  simp only [roundSequence, List.flatMap_cons, execute, List.foldl_append]

private theorem execute_nil (s : Cpu) : execute (roundSequence []) s = s := rfl

attribute [local irreducible] execute round

theorem rounds_numeric (s : Cpu) (active : s.ms = none) (slots : List (Word × Nat)) :
    let out := execute (roundSequence slots) s
    pack (limbWords out) = (readDigits s slots).foldl (transition s) (pack (limbWords s)) ∧ RoundFrame s out := by
  induction slots generalizing s with
  | nil => simp only [execute_nil, readDigits, List.map_nil, List.foldl_nil, true_and]
           exact ⟨rfl, active, fun _ _ => rfl⟩
  | cons p tail ih =>
    let mid := execute (round p.1 p.2) s
    obtain ⟨result, _, frame⟩ := round_effect s p.1 p.2 active
    obtain ⟨fold, rest⟩ := ih mid frame.live
    rw [frame.digits, frame.transition, result] at fold
    simp only [execute_cons, readDigits, List.map_cons, List.foldl_cons]
    exact ⟨fold, frame.trans rest⟩

end Crypto.P256.ModMul.X86_64
