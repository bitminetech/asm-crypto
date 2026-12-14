import Reference.BlsFp12Mul
import Reference.BlsFp12CyclotomicSquare
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFp12CyclotomicSquareStandard

open Crypto.BlsFp6Mul (Pair add subtract product nonresidue reduced coefficients canonical)
open Crypto.BlsFp6Neg (Element Value)

abbrev Inputs := Bool → Element

def canonicalInputs (a : Inputs) := ∀ b, canonical (a b)
def inputs (a : Inputs) (i : Bool × Fin 3) := coefficients (a i.1) i.2
open EthLib.Cryptography.Bls (Fp2 Fp12)
open Crypto.BlsFp6Mul (toFp2 toFp6 fromFp2 fromFp6 fromFp_toFp fp2_add fp2_mul fp2_sub fp2_nonresidue)
open Crypto.BlsFp12Mul (fromFp12)

def decode (a : Inputs) : Fp12 := ⟨toFp6 (a false), toFp6 (a true)⟩

def reference (a : Inputs) := fromFp12 (decode a).cyclotomicSquare

inductive Operand where
  | input (index : Bool × Fin 3)
  | work (index : Fin 11)
  deriving DecidableEq

inductive Operation where
  | multiply (left right : Operand)
  | add (left right : Operand)
  | subtract (left right : Operand)
  | nonresidue (value : Operand)
  deriving DecidableEq

structure Site where
  output : Fin 11
  operation : Operation
  deriving DecidableEq

/-- Each quartic square is consumed before the next. Temporaries occupy
    slots 0–4 and the six disjoint result coefficients occupy slots 5–10. -/
def plan : List Site :=
  [⟨0, .multiply (.input ⟨false, 0⟩) (.input ⟨true, 1⟩)⟩,
   ⟨1, .add (.input ⟨false, 0⟩) (.input ⟨true, 1⟩)⟩,
   ⟨2, .nonresidue (.input ⟨true, 1⟩)⟩,
   ⟨3, .add (.work 2) (.input ⟨false, 0⟩)⟩,
   ⟨4, .multiply (.work 1) (.work 3)⟩,
   ⟨1, .subtract (.work 4) (.work 0)⟩,
   ⟨2, .nonresidue (.work 0)⟩,
   ⟨3, .subtract (.work 1) (.work 2)⟩,
   ⟨1, .add (.work 0) (.work 0)⟩,
   ⟨2, .subtract (.work 3) (.input ⟨false, 0⟩)⟩,
   ⟨4, .add (.work 2) (.work 2)⟩,
   ⟨5, .add (.work 4) (.work 3)⟩,
   ⟨2, .add (.work 1) (.input ⟨true, 1⟩)⟩,
   ⟨4, .add (.work 2) (.work 2)⟩,
   ⟨9, .add (.work 4) (.work 1)⟩,
   ⟨0, .multiply (.input ⟨true, 0⟩) (.input ⟨false, 2⟩)⟩,
   ⟨1, .add (.input ⟨true, 0⟩) (.input ⟨false, 2⟩)⟩,
   ⟨2, .nonresidue (.input ⟨false, 2⟩)⟩,
   ⟨3, .add (.work 2) (.input ⟨true, 0⟩)⟩,
   ⟨4, .multiply (.work 1) (.work 3)⟩,
   ⟨1, .subtract (.work 4) (.work 0)⟩,
   ⟨2, .nonresidue (.work 0)⟩,
   ⟨3, .subtract (.work 1) (.work 2)⟩,
   ⟨1, .add (.work 0) (.work 0)⟩,
   ⟨2, .subtract (.work 3) (.input ⟨false, 1⟩)⟩,
   ⟨4, .add (.work 2) (.work 2)⟩,
   ⟨6, .add (.work 4) (.work 3)⟩,
   ⟨2, .add (.work 1) (.input ⟨true, 2⟩)⟩,
   ⟨4, .add (.work 2) (.work 2)⟩,
   ⟨10, .add (.work 4) (.work 1)⟩,
   ⟨0, .multiply (.input ⟨false, 1⟩) (.input ⟨true, 2⟩)⟩,
   ⟨1, .add (.input ⟨false, 1⟩) (.input ⟨true, 2⟩)⟩,
   ⟨2, .nonresidue (.input ⟨true, 2⟩)⟩,
   ⟨3, .add (.work 2) (.input ⟨false, 1⟩)⟩,
   ⟨4, .multiply (.work 1) (.work 3)⟩,
   ⟨1, .subtract (.work 4) (.work 0)⟩,
   ⟨2, .nonresidue (.work 0)⟩,
   ⟨3, .subtract (.work 1) (.work 2)⟩,
   ⟨1, .add (.work 0) (.work 0)⟩,
   ⟨2, .subtract (.work 3) (.input ⟨false, 2⟩)⟩,
   ⟨4, .add (.work 2) (.work 2)⟩,
   ⟨7, .add (.work 4) (.work 3)⟩,
   ⟨3, .nonresidue (.work 1)⟩,
   ⟨2, .add (.work 3) (.input ⟨true, 0⟩)⟩,
   ⟨4, .add (.work 2) (.work 2)⟩,
   ⟨8, .add (.work 4) (.work 3)⟩]

def Operand.read (input : Bool × Fin 3 → Pair) (work : Fin 11 → Option Pair) : Operand → Option Pair
  | .input i => some (input i)
  | .work i => work i

def Operation.evaluate (input : Bool × Fin 3 → Pair) (work : Fin 11 → Option Pair) :
    Operation → Option Pair
  | .multiply a b => product <$> a.read input work <*> b.read input work
  | .add a b => Crypto.BlsFp6Mul.add <$> a.read input work <*> b.read input work
  | .subtract a b => Crypto.BlsFp6Mul.subtract <$> a.read input work <*> b.read input work
  | .nonresidue a => Crypto.BlsFp6Mul.nonresidue <$> a.read input work

def runPlan (input : Bool × Fin 3 → Pair) (work : Fin 11 → Option Pair) :
    List Site → Option (Fin 11 → Option Pair)
  | [] => some work
  | site :: rest => do
    let result ← site.operation.evaluate input work
    runPlan input (fun i => if i = site.output then some result else work i) rest

def outputs (work : Fin 11 → Option Pair) : Option (Value × Value) := do
  let a ← work 5
  let b ← work 6
  let c ← work 7
  let d ← work 8
  let e ← work 9
  let f ← work 10
  pure ((a, b, c), (d, e, f))

private def coefficient (x : Fp12) (i : Bool × Fin 3) : Fp2 :=
  let half := if i.1 then x.c1 else x.c0
  match i.2.val with
  | 0 => half.c0
  | 1 => half.c1
  | _ => half.c2

private theorem decoded (a : Inputs) (valid : canonicalInputs a) :
    inputs a = fun i => fromFp2 (coefficient (decode a) i) := by
  funext i
  have eq : fromFp2 (toFp2 (inputs a i)) = inputs a i :=
    Prod.ext ((fromFp_toFp _).trans (Nat.mod_eq_of_lt (valid i.1 i.2).1))
      ((fromFp_toFp _).trans (Nat.mod_eq_of_lt (valid i.1 i.2).2))
  apply eq.symm.trans
  rcases i with ⟨b, j⟩
  cases b <;> fin_cases j <;> rfl

private def quartic (c d : Fp2) : Fp2 × Fp2 :=
  let t := c * d
  ((c + d) * (d.mulByOnePlusI + c) - t - t.mulByOnePlusI, t + t)

private def combine (a : Fp12) : Fp12 :=
  let p := quartic a.c0.c0 a.c1.c1
  let q := quartic a.c1.c0 a.c0.c2
  let r := quartic a.c0.c1 a.c1.c2
  let minus := fun t x : Fp2 => (t - x) + (t - x) + t
  let plus := fun t x : Fp2 => (t + x) + (t + x) + t
  ⟨⟨minus p.1 a.c0.c0, minus q.1 a.c0.c1, minus r.1 a.c0.c2⟩,
   ⟨plus r.2.mulByOnePlusI a.c1.c0, plus p.2 a.c1.c1, plus q.2 a.c1.c2⟩⟩

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 32000 in
private theorem arithmetic (x : Fp12) (work : Fin 11 → Option Pair) :
    (runPlan (fun i => fromFp2 (coefficient x i)) work plan).bind outputs =
      some (fromFp12 (combine x)) := by
  simp only [combine, quartic, fromFp12, fromFp6, fp2_add, fp2_mul, fp2_sub, fp2_nonresidue]
  rfl

theorem plan_reference (a : Inputs) (valid : canonicalInputs a) (work : Fin 11 → Option Pair) :
    (runPlan (inputs a) work plan).bind outputs = some (reference a) := by
  rw [decoded a valid, arithmetic, reference, ← Crypto.BlsFp12CyclotomicSquare.coefficient_formula]
  rfl

end Crypto.BlsFp12CyclotomicSquareStandard
