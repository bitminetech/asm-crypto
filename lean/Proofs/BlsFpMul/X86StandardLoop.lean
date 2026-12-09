import Proofs.BlsFpMul.X86StandardRound

namespace Crypto.BlsFpMul.X86_64.StandardCall

open X86
open Crypto.BlsFpMul.X86_64
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack pack_lt)
open Crypto.Kzg.FrMul.X86_64 (inputWord)

def nextRound (start width : Nat) : Nat := start + (143 + width) + 191

def roundSequence (start : Nat) : List (Word × Nat) → List Instr
  | [] => []
  | (off, width) :: rest => round off width start ++ roundSequence (nextRound start width) rest

def endOfRounds (start : Nat) (plan : List (Word × Nat)) : Nat :=
  plan.foldl (fun atPC item => nextRound atPC item.2) start

def digitsOn (s : Cpu) (plan : List (Word × Nat)) : List Nat := plan.map fun (off, _) => (inputWord s .rbx off).toNat

def accumulation (s : Cpu) (seen : List Nat) : Prop :=
  pack (accumulatorWords s) = seen.foldl (step (pack (fetchedLeft s))) 0

private theorem end_bound (start : Nat) (plan : List (Word × Nat)) : start ≤ endOfRounds start plan := by
  induction plan generalizing start with
  | nil => exact le_rfl
  | cons item rest ih =>
    exact Nat.le_trans (show start ≤ nextRound start item.2 from by unfold nextRound; omega) (ih (nextRound start item.2))

private theorem constants_unchanged {s out : Cpu} (memory : out.mem = s.mem) (base : Word) :
    constantWord out base = constantWord s base := by
  funext off
  simp only [constantWord, memory]

private theorem inputs_unchanged {s out : Cpu} (memory : out.mem = s.mem) (kept : BodyFrame s out) :
    fetchedLeft out = fetchedLeft s := by
  simp only [fetchedLeft, inputWord, memory, kept .rsi (by simp [fixedRegisters])]

private theorem digits_unchanged {s out : Cpu} (memory : out.mem = s.mem) (kept : BodyFrame s out)
    (plan : List (Word × Nat)) : digitsOn out plan = digitsOn s plan := by
  simp only [digitsOn, inputWord, memory, kept .rbx (by simp [fixedRegisters])]

private theorem run_nil (s : Cpu) (start : Nat) : execute (roundSequence start []) s = s := rfl

private theorem run_cons (s : Cpu) (start : Nat) (off : Word) (width : Nat) (rest : List (Word × Nat)) :
    execute (roundSequence start ((off, width) :: rest)) s =
      execute (roundSequence (nextRound start width) rest) (execute (round off width start) s) := by
  simp only [roundSequence, execute, List.foldl_append]

attribute [local irreducible] execute round

private theorem extend (f g : Nat → Nat → Nat) (seen : List Nat) (digit current after : Nat)
    (agree : f = g) (initial : current = seen.foldl f 0) (one : after = f current digit) :
    after = (seen ++ [digit]).foldl g 0 := by
  subst g
  rw [one, initial, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rounds_numeric (s : Cpu) (base : Word) (start : Nat) (plan : List (Word × Nat)) (seen : List Nat)
    (live : s.ms = none) (here : s.rip = base + BitVec.ofNat 64 start)
    (space : endOfRounds start plan ≤ Standard.x86ModulusOffset) (valid : ∀ d ∈ seen, d < wordRadix)
    (inverse : constantWord s base 48 = BitVec.ofNat 64 negInverse)
    (pool : pack (correctionConstants s base) = Crypto.BlsFpNeg.modulus) (before : accumulation s seen) :
    let out := execute (roundSequence start plan) s
    accumulation out (seen ++ digitsOn s plan) ∧ RoundFrame s out base (endOfRounds start plan) := by
  induction plan generalizing s start seen with
  | nil =>
    simpa only [run_nil, endOfRounds, List.foldl_nil, digitsOn, List.map_nil, List.append_nil] using
      And.intro before (show RoundFrame s s base start from ⟨rfl, live, here, fun _ _ => rfl⟩)
  | cons item rest ih =>
    obtain ⟨off, width⟩ := item
    let mid := execute (round off width start) s
    let d := (inputWord s .rbx off).toNat
    have layout : endOfRounds start ((off, width) :: rest) = endOfRounds (nextRound start width) rest := rfl
    have remainingSpace : endOfRounds (nextRound start width) rest ≤ Standard.x86ModulusOffset := layout ▸ space
    have startFit : start + (143 + width) + 158 ≤ Standard.x86ModulusOffset := by
      have thisRound : start + (143 + width) + 158 ≤ nextRound start width := by unfold nextRound; omega
      exact thisRound.trans ((end_bound (nextRound start width) rest).trans remainingSpace)
    have small : pack (accumulatorWords s) < radix + Crypto.BlsFpNeg.modulus := by
      unfold accumulation at before
      rw [before]
      exact accumulation_bound _ _ (pack_lt (fetchedLeft s)) valid
    obtain ⟨value, frame⟩ := round_effect s off base width start live here startFit inverse pool small
    have input := inputs_unchanged frame.memory frame.kept
    have nextValue : accumulation mid (seen ++ [d]) :=
      extend (step (pack (fetchedLeft s))) (step (pack (fetchedLeft mid))) seen d
        (pack (accumulatorWords s)) (pack (accumulatorWords mid))
        (congrArg (fun words => step (pack words)) input.symm) before value
    have validMore : ∀ digit ∈ seen ++ [d], digit < wordRadix := by
      intro digit mem
      rcases List.mem_append.mp mem with old | new
      · exact valid digit old
      · rw [List.mem_singleton.mp new]
        exact (inputWord s .rbx off).isLt
    have same : constantWord mid base = constantWord s base := constants_unchanged frame.memory base
    have inv : constantWord mid base 48 = BitVec.ofNat 64 negInverse := by rw [same]; exact inverse
    have tab : pack (correctionConstants mid base) = Crypto.BlsFpNeg.modulus := by
      simpa only [correctionConstants, same] using pool
    obtain ⟨all, tail⟩ := ih mid (nextRound start width) (seen ++ [d]) frame.live frame.pc
      remainingSpace validMore inv tab nextValue
    rw [digits_unchanged frame.memory frame.kept rest, List.append_assoc, List.singleton_append] at all
    change accumulation (execute (roundSequence start ((off, width) :: rest)) s) _ ∧ _
    rw [run_cons, layout]
    exact ⟨all, ⟨tail.memory.trans frame.memory, tail.live, tail.pc,
      fun r kept => (tail.kept r kept).trans (frame.kept r kept)⟩⟩

end Crypto.BlsFpMul.X86_64.StandardCall
