import Proofs.BlsFpMul.RISCVRound

namespace Crypto.BlsFpMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.Kzg.FrMul (pack pack_lt)

def roundSequence (offsets : List Addr) : List Op := offsets.flatMap round

def readDigits (s : CPU) (offsets : List Addr) : List Nat :=
  offsets.map fun off => (digit s off).toNat

def accumulation (s : CPU) (seen : List Nat) : Prop :=
  pack (shiftedWords s) = seen.foldl (step (pack (inputWords s))) 0

structure RoundFrame (s out : CPU) : Prop where
  memory : out.mem = s.mem
  registers : ∀ r ∈ roundSaved, out.reg r = s.reg r

theorem RoundFrame.trans {s mid out : CPU} (first : RoundFrame s mid)
    (rest : RoundFrame mid out) : RoundFrame s out :=
  ⟨rest.memory.trans first.memory, fun r kept =>
    (rest.registers r kept).trans (first.registers r kept)⟩

private theorem RoundFrame.inputs {s out : CPU} (frame : RoundFrame s out) :
    inputWords out = inputWords s := by
  simp only [inputWords, frame.registers 13 (by decide), frame.registers 14 (by decide),
    frame.registers 15 (by decide), frame.registers 16 (by decide),
    frame.registers 17 (by decide), frame.registers 8 (by decide)]

private theorem RoundFrame.constants {s out : CPU} (frame : RoundFrame s out) :
    constantWord out = constantWord s := by
  funext off
  simp only [constantWord, frame.memory, frame.registers 23 (by decide)]

private theorem RoundFrame.digits {s out : CPU} (frame : RoundFrame s out)
    (offsets : List Addr) : readDigits out offsets = readDigits s offsets := by
  simp only [readDigits, digit, frame.memory, frame.registers 12 (by decide)]

private theorem execute_cons (s : CPU) (off : Addr) (rest : List Addr) :
    execute (roundSequence (off :: rest)) s = execute (roundSequence rest) (execute (round off) s) := by
  simp only [roundSequence, List.flatMap_cons, execute, List.foldl_append]

private theorem execute_nil (s : CPU) : execute (roundSequence []) s = s := rfl

attribute [local irreducible] execute round

private theorem extend_accumulation (f g : Nat → Nat → Nat) (seen : List Nat)
    (d current next : Nat) (same : f = g) (before : current = seen.foldl f 0)
    (transition : next = f current d) : next = (seen ++ [d]).foldl g 0 := by
  subst g
  rw [transition, before, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem seen_bound (s : CPU) (seen : List Nat) (valid : ∀ d ∈ seen, d < wordRadix)
    (value : accumulation s seen) : pack (shiftedWords s) < radix + Crypto.BlsFpNeg.modulus := by
  unfold accumulation at value
  rw [value]
  exact accumulation_bound _ _ (by simpa only [inputWords, List.length_cons, List.length_nil] using pack_lt (inputWords s)) valid

theorem rounds_numeric (s : CPU) (offsets : List Addr) (seen : List Nat)
    (valid : ∀ d ∈ seen, d < wordRadix) (inverse : constantWord s 48 = BitVec.ofNat 64 negInverse)
    (pool : pack (constantsWords s) = Crypto.BlsFpNeg.modulus) (before : accumulation s seen) :
    let out := execute (roundSequence offsets) s
    accumulation out (seen ++ readDigits s offsets) ∧ RoundFrame s out := by
  induction offsets generalizing s seen with
  | nil =>
    simpa only [execute_nil, readDigits, List.map_nil, List.append_nil] using
      And.intro before (show RoundFrame s s from ⟨rfl, fun _ _ => rfl⟩)
  | cons off rest ih =>
    let mid := execute (round off) s
    let d := (digit s off).toNat
    obtain ⟨transition, memory, kept⟩ := round_numeric s off inverse pool (seen_bound s seen valid before)
    have frame : RoundFrame s mid := ⟨memory, kept⟩
    have current : accumulation mid (seen ++ [d]) :=
      extend_accumulation (step (pack (inputWords s))) (step (pack (inputWords mid)))
        seen d (pack (shiftedWords s)) (pack (shiftedWords mid))
        (congrArg (fun words => step (pack words)) frame.inputs.symm) before transition
    have nextValid : ∀ word ∈ seen ++ [d], word < wordRadix := by
      intro word member
      rcases List.mem_append.mp member with prior | latest
      · exact valid word prior
      · rw [List.mem_singleton.mp latest]
        exact (digit s off).isLt
    have nextInverse : constantWord mid 48 = BitVec.ofNat 64 negInverse := by
      rw [frame.constants]
      exact inverse
    have nextPool : pack (constantsWords mid) = Crypto.BlsFpNeg.modulus := by
      simpa only [constantsWords, frame.constants] using pool
    obtain ⟨result, final⟩ := ih mid (seen ++ [d]) nextValid nextInverse nextPool current
    rw [frame.digits rest, List.append_assoc, List.singleton_append] at result
    change accumulation (execute (roundSequence (off :: rest)) s) _ ∧ _
    rw [execute_cons]
    exact ⟨result, frame.trans final⟩

end Crypto.BlsFpMul.RISCV64
