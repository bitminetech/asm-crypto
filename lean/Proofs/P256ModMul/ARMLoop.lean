import Proofs.P256ModMul.ARMRounds

namespace Crypto.P256.ModMul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrMul (pack pack_lt)
open Crypto.Kzg.FrMul.ARM64 (TableReads)

def digitAt (s : Arm64.State) (off : Word) : Nat :=
  (s.mem.read64 (s.readReg64 .x2 + off)).toNat

def inputDigits (s : Arm64.State) (offsets : List Word) : List Nat := offsets.map (digitAt s)

def digitReads (s : Arm64.State) (offsets : List Word) : Prop :=
  ∀ off ∈ offsets, s.mem.canRead (s.readReg64 .x2 + off) 8 = true

def modulus (s : Arm64.State) : Nat := pack (tableWords s)

def inverse (s : Arm64.State) : Nat := (s.mem.read64 (s.readReg64 .x3 + 32#64)).toNat

structure Constants (s : Arm64.State) : Prop where
  read : TableReads s.mem (s.readReg64 .x3)
  inverseRead : s.mem.canRead (s.readReg64 .x3 + 32#64) 8 = true
  valid : Modulus (modulus s) (inverse s)

structure RoundFrame (s t : Arm64.State) : Prop where
  memory : t.mem = s.mem
  status : t.status = s.status
  inputs : t.readReg64 .x2 = s.readReg64 .x2
  table : t.readReg64 .x3 = s.readReg64 .x3
  output : t.readReg64 .x0 = s.readReg64 .x0
  link : t.readReg64 .lr = s.readReg64 .lr
  left : multiplicand t = multiplicand s

theorem RoundFrame.refl (s : Arm64.State) : RoundFrame s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RoundFrame.trans {s t u : Arm64.State} (a : RoundFrame s t) (b : RoundFrame t u) : RoundFrame s u :=
  ⟨b.memory.trans a.memory, b.status.trans a.status, b.inputs.trans a.inputs, b.table.trans a.table,
    b.output.trans a.output, b.link.trans a.link, b.left.trans a.left⟩

theorem RoundFrame.modulus {s t : Arm64.State} (frame : RoundFrame s t) : modulus t = modulus s := by
  simp only [ARM64.modulus, tableWords, frame.memory, frame.table]

theorem RoundFrame.inverse {s t : Arm64.State} (frame : RoundFrame s t) : inverse t = inverse s := by
  simp only [ARM64.inverse, frame.memory, frame.table]

theorem RoundFrame.constants {s t : Arm64.State} (frame : RoundFrame s t) (before : Constants s) : Constants t := by
  constructor
  · rw [frame.memory, frame.table]; exact before.read
  · rw [frame.memory, frame.table]; exact before.inverseRead
  · rw [frame.modulus, frame.inverse]; exact before.valid

private theorem RoundFrame.keepReads {s t : Arm64.State} (frame : RoundFrame s t)
    (offsets : List Word) (reads : digitReads s offsets) : digitReads t offsets := by
  intro off member
  rw [frame.memory, frame.inputs]
  exact reads off member

theorem RoundFrame.sameDigits {s t : Arm64.State} (frame : RoundFrame s t)
    (offsets : List Word) : inputDigits t offsets = inputDigits s offsets := by
  unfold inputDigits
  congr 1
  funext off
  simp only [digitAt, frame.memory, frame.inputs]

private theorem preserve_multiplicand (s : Arm64.State) (off : Word) :
    multiplicand (runDecoded (round off) s) = multiplicand s := by
  have saved := round_registers s off
  have h4 : (runDecoded (round off) s).readReg64 .x4 = s.readReg64 .x4 := saved.regs 4#5 (by decide)
  have h5 : (runDecoded (round off) s).readReg64 .x5 = s.readReg64 .x5 := saved.regs 5#5 (by decide)
  have h6 : (runDecoded (round off) s).readReg64 .x6 = s.readReg64 .x6 := saved.regs 6#5 (by decide)
  have h7 : (runDecoded (round off) s).readReg64 .x7 = s.readReg64 .x7 := saved.regs 7#5 (by decide)
  simp only [multiplicand, h4, h5, h6, h7]

def roundsCode (offsets : List Word) : List Arm64.Instr := offsets.flatMap round

theorem rounds_nil (s : Arm64.State) : runDecoded (roundsCode []) s = s := rfl

theorem rounds_cons (s : Arm64.State) (off : Word) (rest : List Word) :
    runDecoded (roundsCode (off :: rest)) s = runDecoded (roundsCode rest) (runDecoded (round off) s) := by
  simp only [roundsCode, List.flatMap_cons, run_append]

attribute [local irreducible] runDecoded round

def accumulatorAfter (s : Arm64.State) (seen : List Nat) : Prop :=
  pack (lowAccumulator s) = seen.foldl (step (modulus s) (inverse s) (pack (multiplicand s))) 0

private theorem valid_append_digit (s : Arm64.State) (seen : List Nat) (off : Word)
    (valid : ∀ digit ∈ seen, digit < wordRadix) :
    ∀ digit ∈ seen ++ [digitAt s off], digit < wordRadix := by
  intro digit member
  rcases List.mem_append.mp member with previous | current
  · exact valid _ previous
  · rw [List.mem_singleton.mp current]
    exact (s.mem.read64 (s.readReg64 .x2 + off)).isLt

private theorem step_frame (s : Arm64.State) (off : Word) (seen : List Nat)
    (valid : ∀ d ∈ seen, d < wordRadix) (read : s.mem.canRead (s.readReg64 .x2 + off) 8 = true)
    (constants : Constants s) (value : accumulatorAfter s seen) :
    accumulatorAfter (runDecoded (round off) s) (seen ++ [digitAt s off]) ∧ RoundFrame s (runDecoded (round off) s) := by
  have leftBound : pack (multiplicand s) < radix := by
    simpa only [multiplicand, List.length_cons, List.length_nil] using pack_lt (multiplicand s)
  have space : pack (lowAccumulator s) < radix + modulus s := by
    rw [show pack (lowAccumulator s) = _ from value]
    exact accumulation_bound _ _ _ constants.valid seen leftBound valid
  obtain ⟨result, mem, status⟩ := round_numeric s off read constants.read constants.inverseRead space
  let out := runDecoded (round off) s
  have regs := round_registers s off
  have frame : RoundFrame s out :=
    ⟨mem, status, regs.regs 2#5 (by decide), regs.regs 3#5 (by decide), regs.regs 0#5 (by decide),
      regs.regs 30#5 (by decide), preserve_multiplicand s off⟩
  refine ⟨?_, frame⟩
  unfold accumulatorAfter
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, frame.modulus, frame.inverse, frame.left,
    ← show pack (lowAccumulator s) = _ from value]
  exact result

theorem rounds_numeric (s : Arm64.State) (offsets : List Word) (seen : List Nat)
    (valid : ∀ digit ∈ seen, digit < wordRadix) (reads : digitReads s offsets) (constants : Constants s)
    (value : accumulatorAfter s seen) :
    accumulatorAfter (runDecoded (roundsCode offsets) s) (seen ++ inputDigits s offsets) ∧
      RoundFrame s (runDecoded (roundsCode offsets) s) := by
  induction offsets generalizing s seen with
  | nil => simpa only [rounds_nil, inputDigits, List.map_nil, List.append_nil] using And.intro value (RoundFrame.refl s)
  | cons off rest ih =>
    let mid := runDecoded (round off) s
    obtain ⟨after, frame⟩ := step_frame s off seen valid (reads off (by simp)) constants value
    have more : digitReads s rest := fun o member => reads o (List.mem_cons_of_mem _ member)
    obtain ⟨restValue, restFrame⟩ := ih mid (seen ++ [digitAt s off]) (valid_append_digit s seen off valid)
      (frame.keepReads rest more) (frame.constants constants) after
    rw [frame.sameDigits rest, List.append_assoc, List.singleton_append] at restValue
    rw [rounds_cons]
    exact ⟨restValue, frame.trans restFrame⟩

end Crypto.P256.ModMul.ARM64
