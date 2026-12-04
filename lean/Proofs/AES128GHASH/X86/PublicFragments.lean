import Proofs.AES128GHASH.X86.CallReplay

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event accessForms AccessForm ScalarLeaf dataAccesses_forms linear_pc)
open Crypto.HMACSHA256.X86_64 (scalar_accesses)

private theorem scalar_length {i : Instr} (scalar : ScalarLeaf i) (s t : Cpu)
    {left right : List DataAccess} (seenLeft : accesses s i = some left) (seenRight : accesses t i = some right) :
    left.length = right.length := by
  rw [common_accesses (.scalar scalar), scalar_accesses scalar, dataAccesses_forms _ _ scalar] at seenLeft seenRight
  cases known : accessForms i with
  | none => simp [known] at seenLeft
  | some forms =>
    rw [known, Option.map_some, Option.some.injEq] at seenLeft seenRight
    rw [← seenLeft, ← seenRight, List.length_map, List.length_map]

theorem Replay.current_live {base : Val} {auth : Authority} {s out : Cpu}
    {i : Instr} {rest : List Instr} {events : List Event}
    (path : Replay base auth s (i :: rest) events out) : s.ms = none := by
  cases path with
  | step live _ _ _ _ _ _ => exact live

private theorem data_split {a b x y : List DataAccess} (same : a ++ x = b ++ y)
    (arity : a.length = b.length) : a = b ∧ x = y := by
  have first := congrArg (List.take a.length) same
  have last := congrArg (List.drop a.length) same
  have fromLeft : (a ++ x).take a.length = a := by simp
  have fromRight : (b ++ y).take a.length = b := by rw [arity]; simp
  have tailLeft : (a ++ x).drop a.length = x := by simp
  have tailRight : (b ++ y).drop a.length = y := by rw [arity]; simp
  rw [fromLeft, fromRight] at first
  rw [tailLeft, tailRight] at last
  exact ⟨first, last⟩

set_option maxRecDepth 8192 in
theorem fragment_public {base : Val} {a b : Authority} {s t outS outT : Cpu} {off : Nat}
    {ops : List Instr} {left right : List Event}
    (checked : checkFragment off ops = true) (pc : s.rip = t.rip)
    (observed : dataTrace ops s = dataTrace ops t)
    (pathS : Replay base a s ops left outS) (pathT : Replay base b t ops right outT) :
    left = right := by
  induction ops generalizing s t off left right with
  | nil => cases pathS; cases pathT; rfl
  | cons i rest ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨_, accepted⟩, straight⟩, next⟩ := checked
    obtain ⟨⟨form, same⟩, _⟩ := Option.isSome_iff_exists.mp accepted
    have scalar : ScalarLeaf i := ⟨form, same⟩
    cases pathS with
    | step liveS _ _ _ seenS _ tailS =>
      cases pathT with
      | step liveT _ _ _ seenT _ tailT =>
        simp only [dataTrace, seenS, seenT, Option.getD_some] at observed
        obtain ⟨first, restData⟩ := data_split observed (scalar_length scalar s t seenS seenT)
        cases rest with
        | nil => cases tailS; cases tailT; rw [pc, first]
        | cons later tail =>
          have forward : (X86.step i s).rip = (X86.step i t).rip := by
            have linear : Crypto.X86_64.linear i = true := by simpa using straight
            rw [linear_pc scalar liveS tailS.current_live linear, linear_pc scalar liveT tailT.current_live linear, pc]
          rw [pc, first, ih next forward restData tailS tailT]

#print axioms fragment_public
end AES128GHASH.X86_64
