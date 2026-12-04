import Proofs.BlsFpMul.ARMRounds

namespace Crypto.BlsFpMul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrMul (pack pack_lt)

def digitAt (s : Arm64.State) (off : Word) : Nat :=
  (s.mem.read64 (s.readReg64 .x2 + off)).toNat

def digitReads (s : Arm64.State) (offsets : List Word) : Prop :=
  ∀ off ∈ offsets, s.mem.canRead (s.readReg64 .x2 + off) 8 = true

structure Constants (s : Arm64.State) : Prop where
  read : TableReads s.mem (s.readReg64 .x20)
  inverseRead : s.mem.canRead (s.readReg64 .x20 + 48#64) 8 = true
  inverse : s.mem.read64 (s.readReg64 .x20 + 48#64) = BitVec.ofNat 64 negInverse
  value : pack (tableWords s) = Crypto.BlsFpNeg.modulus

private theorem Constants.keep {s t : Arm64.State} (original : Constants s)
    (memory : t.mem = s.mem) (address : t.readReg64 .x20 = s.readReg64 .x20) : Constants t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [memory, address]; exact original.read
  · rw [memory, address]; exact original.inverseRead
  · rw [memory, address]; exact original.inverse
  · simpa only [tableWords, memory, address] using original.value

private theorem preserve_multiplicand (s : Arm64.State) (off : Word) :
    multiplicand (runDecoded (round off) s) = multiplicand s := by
  have saved := round_registers s off
  have h3 : (runDecoded (round off) s).readReg64 .x3 = s.readReg64 .x3 := saved.regs 3#5 (by decide)
  have h4 : (runDecoded (round off) s).readReg64 .x4 = s.readReg64 .x4 := saved.regs 4#5 (by decide)
  have h5 : (runDecoded (round off) s).readReg64 .x5 = s.readReg64 .x5 := saved.regs 5#5 (by decide)
  have h6 : (runDecoded (round off) s).readReg64 .x6 = s.readReg64 .x6 := saved.regs 6#5 (by decide)
  have h7 : (runDecoded (round off) s).readReg64 .x7 = s.readReg64 .x7 := saved.regs 7#5 (by decide)
  have h8 : (runDecoded (round off) s).readReg64 .x8 = s.readReg64 .x8 := saved.regs 8#5 (by decide)
  simp only [multiplicand, h3, h4, h5, h6, h7, h8]

def roundsCode (offsets : List Word) : List Arm64.Instr := offsets.flatMap round

theorem rounds_nil (s : Arm64.State) : runDecoded (roundsCode []) s = s := rfl

theorem rounds_cons (s : Arm64.State) (off : Word) (rest : List Word) :
    runDecoded (roundsCode (off :: rest)) s = runDecoded (roundsCode rest) (runDecoded (round off) s) := by
  simp only [roundsCode, List.flatMap_cons, run_append]

attribute [local irreducible] runDecoded round

def digitsOn (s : Arm64.State) (offsets : List Word) : List Nat := offsets.map (digitAt s)

def accumulatorAfter (s : Arm64.State) (seen : List Nat) : Prop :=
  pack (lowAccumulator s) = seen.foldl (step (pack (multiplicand s))) 0

structure RoundFrame (s t : Arm64.State) : Prop where
  memory : t.mem = s.mem
  status : t.status = s.status
  inputs : t.readReg64 .x2 = s.readReg64 .x2
  table : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x0 = s.readReg64 .x0
  link : t.readReg64 .lr = s.readReg64 .lr
  left : multiplicand t = multiplicand s

theorem RoundFrame.refl (s : Arm64.State) : RoundFrame s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RoundFrame.trans {s t u : Arm64.State} (a : RoundFrame s t) (b : RoundFrame t u) : RoundFrame s u :=
  ⟨b.memory.trans a.memory, b.status.trans a.status, b.inputs.trans a.inputs, b.table.trans a.table,
   b.output.trans a.output, b.link.trans a.link, b.left.trans a.left⟩

private theorem RoundFrame.keepReads {s t : Arm64.State} (frame : RoundFrame s t)
    (offsets : List Word) (reads : digitReads s offsets) : digitReads t offsets := by
  intro off member
  rw [frame.memory, frame.inputs]
  exact reads off member

private theorem RoundFrame.sameDigits {s t : Arm64.State} (frame : RoundFrame s t)
    (offsets : List Word) : digitsOn t offsets = digitsOn s offsets := by
  have same : digitAt t = digitAt s := by
    funext off
    simp only [digitAt, frame.memory, frame.inputs]
  simp only [digitsOn, same]

private theorem valid_append_digit (s : Arm64.State) (seen : List Nat) (off : Word)
    (valid : ∀ digit ∈ seen, digit < wordRadix) :
    ∀ digit ∈ seen ++ [digitAt s off], digit < wordRadix := by
  intro digit member
  rcases List.mem_append.mp member with previous | current
  · exact valid _ previous
  · rw [List.mem_singleton.mp current]
    exact (s.mem.read64 (s.readReg64 .x2 + off)).isLt

private theorem keep_frame (s : Arm64.State) (off : Word)
    (memory : (runDecoded (round off) s).mem = s.mem)
    (status : (runDecoded (round off) s).status = s.status) :
    RoundFrame s (runDecoded (round off) s) := by
  have regs := round_registers s off
  exact ⟨memory, status, regs.regs 2#5 (by decide), regs.regs 20#5 (by decide),
    regs.regs 0#5 (by decide), regs.regs 30#5 (by decide), preserve_multiplicand s off⟩

private theorem fold_step_from_value (f g : Nat → Nat → Nat) (seen : List Nat)
    (digit current next : Nat) (same : f = g) (initial : current = seen.foldl f 0)
    (transition : next = f current digit) : next = (seen ++ [digit]).foldl g 0 := by
  subst g
  rw [transition, initial, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem charge_digit (s next : Arm64.State) (off : Word) (seen : List Nat)
    (same : multiplicand next = multiplicand s) (value : accumulatorAfter s seen)
    (numeric : pack (lowAccumulator next) =
      step (pack (multiplicand s)) (pack (lowAccumulator s)) (digitAt s off)) :
    accumulatorAfter next (seen ++ [digitAt s off]) :=
  fold_step_from_value (step (pack (multiplicand s))) (step (pack (multiplicand next)))
    seen (digitAt s off) (pack (lowAccumulator s)) (pack (lowAccumulator next))
    (congrArg (fun words => step (pack words)) same.symm) value numeric

private theorem bound_input (s : Arm64.State) (seen : List Nat)
    (valid : ∀ d ∈ seen, d < wordRadix) (value : accumulatorAfter s seen) :
    pack (lowAccumulator s) < radix + Crypto.BlsFpNeg.modulus := by
  have leftBound : pack (multiplicand s) < radix := by
    simpa only [multiplicand, List.length_cons, List.length_nil] using pack_lt (multiplicand s)
  unfold accumulatorAfter at value
  rw [value]
  exact accumulation_bound _ _ leftBound valid

private theorem step_frame (s : Arm64.State) (off : Word) (seen : List Nat)
    (valid : ∀ d ∈ seen, d < wordRadix) (read : s.mem.canRead (s.readReg64 .x2 + off) 8 = true)
    (constants : Constants s) (value : accumulatorAfter s seen) :
    accumulatorAfter (runDecoded (round off) s) (seen ++ [digitAt s off]) ∧
      RoundFrame s (runDecoded (round off) s) := by
  obtain ⟨result, mem, status⟩ := round_numeric s off read constants.read constants.inverseRead
    constants.inverse constants.value (bound_input s seen valid value)
  have frame := keep_frame s off mem status
  exact ⟨charge_digit s _ off seen frame.left value result, frame⟩

theorem rounds_numeric (s : Arm64.State) (offsets : List Word) (seen : List Nat)
    (valid : ∀ digit ∈ seen, digit < wordRadix) (reads : digitReads s offsets)
    (constants : Constants s) (value : accumulatorAfter s seen) :
    accumulatorAfter (runDecoded (roundsCode offsets) s) (seen ++ digitsOn s offsets) ∧
      RoundFrame s (runDecoded (roundsCode offsets) s) := by
  induction offsets generalizing s seen with
  | nil =>
    simpa only [rounds_nil, digitsOn, List.map_nil, List.append_nil] using And.intro value (RoundFrame.refl s)
  | cons off rest ih =>
    let mid := runDecoded (round off) s
    obtain ⟨after, frame⟩ := step_frame s off seen valid (reads off (by simp)) constants value
    have more : digitReads s rest := fun o member => reads o (List.mem_cons_of_mem _ member)
    obtain ⟨restValue, restFrame⟩ := ih mid (seen ++ [digitAt s off]) (valid_append_digit s seen off valid)
      (frame.keepReads rest more) (constants.keep frame.memory frame.table) after
    rw [frame.sameDigits rest, List.append_assoc, List.singleton_append] at restValue
    rw [rounds_cons]
    exact ⟨restValue, frame.trans restFrame⟩

end Crypto.BlsFpMul.ARM64
