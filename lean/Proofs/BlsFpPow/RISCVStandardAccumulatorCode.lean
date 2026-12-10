import Proofs.BlsFpPow.RISCVStandardSeedPath

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

def skipRounds : Op := .core (scalar (.jump 172#64) 2)

def digitOffset : List Op := [.core (scalar (.addi 5 0 48#64) 4), .core (.mul false 5 21 5)]

def leadingArgs : List Op := digitOffset ++
  [.core (scalar (.add 20 2 5) 4), .core (scalar (.addi 20 20 48#64) 4),
   .core (scalar (.add 29 0 20) 2), .core (scalar (.add 30 0 2) 2), .core (scalar (.addi 7 0 6#64) 2)]

def multiplyArgs : List Op := digitOffset ++
  [.core (scalar (.add 11 2 5) 4), .core (scalar (.addi 11 11 48#64) 4),
   .core (scalar (.add 10 0 2) 2), .core (scalar (.addi 12 2 48#64) 2)]

abbrev SquareSite := Fin 4

def squareArgs (site : SquareSite) : List Op :=
  if site.val % 2 = 0 then
    [.core (scalar (.add 10 0 2) 2), .core (scalar (.add 11 0 10) 2), .core (scalar (.addi 12 2 48#64) 2)]
  else
    [.core (scalar (.addi 10 2 48#64) 2), .core (scalar (.add 11 0 10) 2), .core (scalar (.add 12 0 2) 2)]

def outputArgs : List Op :=
  [.core (scalar (.add 29 0 2) 2), .core (scalar (.add 30 0 9) 2), .core (scalar (.addi 7 0 6#64) 2)]

def squareOffset (site : SquareSite) : Nat := 272 + 10 * site.val
def squareCall (site : SquareSite) : Site := ⟨site.val + 1, by have := site.isLt; omega⟩

set_option maxRecDepth 16000 in
theorem accumulator_layout :
    parse 224 = some skipRounds ∧
    (addresses leadingArgs 226).map parse = leadingArgs.map some ∧
    (addresses multiplyArgs 340).map parse = multiplyArgs.map some ∧
    (addresses outputArgs 396).map parse = outputArgs.map some ∧
    ∀ site : SquareSite, (addresses (squareArgs site) (squareOffset site)).map parse = (squareArgs site).map some ∧
      squareOffset site + 6 = siteOffset (squareCall site) ∧ siteOffset (squareCall site) + 4 = squareOffset site + 10 := by
  decide +kernel

theorem skip_effect (s : CPU) : skipRounds.step s = {s with pc := s.pc + 172#64} := rfl

theorem skip_fetch : FetchOnly skipRounds := ⟨fun _ => rfl, by decide⟩

theorem leading_linear : ∀ op ∈ leadingArgs, FetchLinear op := by
  intro op h
  simp only [leadingArgs, digitOffset, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

theorem multiply_linear : ∀ op ∈ multiplyArgs, FetchLinear op := by
  intro op h
  simp only [multiplyArgs, digitOffset, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

theorem square_linear (site : SquareSite) : ∀ op ∈ squareArgs site, FetchLinear op := by
  fin_cases site <;> intro op h
  all_goals simp only [squareArgs, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals rcases h with rfl | rfl | rfl <;> exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

theorem output_linear : ∀ op ∈ outputArgs, FetchLinear op := by
  intro op h
  simp only [outputArgs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

end Crypto.BlsFpPow.RISCV64.Standard
