#!/usr/bin/env bash
set -euo pipefail
mapfile -t roots < <(
  git grep -hE '^(public )?import Mathlib\.' -- \
    lean/Imports/ethlib lean/Models lean/Proofs lean/Reference tests/runner/lean |
    awk '{print ($1 == "public" ? $3 : $2)}' | sort -u
)
test "${#roots[@]}" -gt 0
lake exe cache get "${roots[@]}" \
  Mathlib.Data.List.Induction Mathlib.Data.List.Range Mathlib.Data.Nat.Find \
  Mathlib.Data.Nat.Sqrt Mathlib.Data.Nat.ModEq Mathlib.Logic.Basic \
  Mathlib.Data.Fintype.Fin Mathlib.Tactic.FinCases Mathlib.Tactic.IntervalCases \
  Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring \
  Mathlib.Algebra.QuadraticAlgebra.Basic Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point \
  Mathlib.NumberTheory.LucasPrimality Mathlib.FieldTheory.Finite.Basic \
  Mathlib.Tactic.LinearCombination Mathlib.Tactic.Module
