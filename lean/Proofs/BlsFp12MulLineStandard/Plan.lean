import Reference.BlsFp12Mul
import Proofs.BlsFp12MulLine.Sparse
import EthLib.Cryptography.Proofs.Bls.Fp12
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFp12MulLineStandard

open Crypto.BlsFp6Mul (Pair add subtract product nonresidue reduced coefficients canonical)
open Crypto.BlsFp6Neg (Element Value)

abbrev Inputs := Fin 3 → Element

def canonicalInputs (a : Inputs) := ∀ b, canonical (a b)
def inputs (a : Inputs) (i : Fin 3 × Fin 3) := coefficients (a i.1) i.2
open EthLib.Cryptography.Bls (Fp2 Fp6 Fp12)
open Crypto.BlsFp6Mul (toFp2 toFp6 fromFp2 fromFp6 fromFp_toFp fp2_add fp2_mul fp2_sub fp2_nonresidue)
open Crypto.BlsFp12Mul (fromFp12)

def decode (a : Inputs) : Fp12 := ⟨toFp6 (a 0), toFp6 (a 1)⟩

def sparse (p : Fp6) : Fp12 :=
  ⟨⟨p.c0, p.c1, EthLib.Cryptography.Fp2.zero⟩,
    ⟨EthLib.Cryptography.Fp2.zero, p.c2, EthLib.Cryptography.Fp2.zero⟩⟩

def reference (a : Inputs) :=
  fromFp12 (Fp12.mul (decode a) (sparse (toFp6 (a 2))))

inductive Operand where
  | input (index : Fin 3 × Fin 3)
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

/-- The two halves share five temporary Fp2 elements. Slots 5–10
    hold the six disjoint output coefficients. -/
def plan : List Site :=
  [⟨0, .multiply (.input ⟨0, 0⟩) (.input ⟨2, 0⟩)⟩,
   ⟨1, .multiply (.input ⟨0, 1⟩) (.input ⟨2, 1⟩)⟩,
   ⟨2, .add (.input ⟨0, 0⟩) (.input ⟨0, 1⟩)⟩,
   ⟨3, .add (.input ⟨2, 0⟩) (.input ⟨2, 1⟩)⟩,
   ⟨4, .multiply (.work 2) (.work 3)⟩,
   ⟨2, .subtract (.work 4) (.work 0)⟩,
   ⟨3, .subtract (.work 2) (.work 1)⟩,
   ⟨4, .multiply (.input ⟨1, 2⟩) (.input ⟨2, 2⟩)⟩,
   ⟨2, .nonresidue (.work 4)⟩,
   ⟨6, .add (.work 3) (.work 2)⟩,
   ⟨2, .multiply (.input ⟨0, 2⟩) (.input ⟨2, 1⟩)⟩,
   ⟨3, .nonresidue (.work 2)⟩,
   ⟨4, .add (.work 3) (.work 0)⟩,
   ⟨2, .multiply (.input ⟨1, 1⟩) (.input ⟨2, 2⟩)⟩,
   ⟨3, .nonresidue (.work 2)⟩,
   ⟨5, .add (.work 4) (.work 3)⟩,
   ⟨2, .multiply (.input ⟨0, 2⟩) (.input ⟨2, 0⟩)⟩,
   ⟨3, .add (.work 2) (.work 1)⟩,
   ⟨4, .multiply (.input ⟨1, 0⟩) (.input ⟨2, 2⟩)⟩,
   ⟨7, .add (.work 3) (.work 4)⟩,
   ⟨0, .multiply (.input ⟨1, 0⟩) (.input ⟨2, 0⟩)⟩,
   ⟨1, .multiply (.input ⟨1, 1⟩) (.input ⟨2, 1⟩)⟩,
   ⟨2, .add (.input ⟨1, 0⟩) (.input ⟨1, 1⟩)⟩,
   ⟨3, .add (.input ⟨2, 0⟩) (.input ⟨2, 1⟩)⟩,
   ⟨4, .multiply (.work 2) (.work 3)⟩,
   ⟨2, .subtract (.work 4) (.work 0)⟩,
   ⟨3, .subtract (.work 2) (.work 1)⟩,
   ⟨4, .multiply (.input ⟨0, 0⟩) (.input ⟨2, 2⟩)⟩,
   ⟨9, .add (.work 3) (.work 4)⟩,
   ⟨2, .multiply (.input ⟨1, 2⟩) (.input ⟨2, 1⟩)⟩,
   ⟨3, .nonresidue (.work 2)⟩,
   ⟨4, .add (.work 3) (.work 0)⟩,
   ⟨2, .multiply (.input ⟨0, 2⟩) (.input ⟨2, 2⟩)⟩,
   ⟨3, .nonresidue (.work 2)⟩,
   ⟨8, .add (.work 4) (.work 3)⟩,
   ⟨2, .multiply (.input ⟨1, 2⟩) (.input ⟨2, 0⟩)⟩,
   ⟨3, .add (.work 2) (.work 1)⟩,
   ⟨4, .multiply (.input ⟨0, 1⟩) (.input ⟨2, 2⟩)⟩,
   ⟨10, .add (.work 3) (.work 4)⟩]

def Operand.read (input : Fin 3 × Fin 3 → Pair) (work : Fin 11 → Option Pair) : Operand → Option Pair
  | .input i => some (input i)
  | .work i => work i

def Operation.evaluate (input : Fin 3 × Fin 3 → Pair) (work : Fin 11 → Option Pair) :
    Operation → Option Pair
  | .multiply a b => product <$> a.read input work <*> b.read input work
  | .add a b => Crypto.BlsFp6Mul.add <$> a.read input work <*> b.read input work
  | .subtract a b => Crypto.BlsFp6Mul.subtract <$> a.read input work <*> b.read input work
  | .nonresidue a => Crypto.BlsFp6Mul.nonresidue <$> a.read input work

def runPlan (input : Fin 3 × Fin 3 → Pair) (work : Fin 11 → Option Pair) :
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

private def coefficient (x : Fp12) (p : Fp6) (i : Fin 3 × Fin 3) : Fp2 :=
  let half := match i.1.val with | 0 => x.c0 | 1 => x.c1 | _ => p
  match i.2.val with
  | 0 => half.c0
  | 1 => half.c1
  | _ => half.c2

private theorem decoded (a : Inputs) (valid : canonicalInputs a) :
    inputs a = fun i => fromFp2 (coefficient (decode a) (toFp6 (a 2)) i) := by
  funext i
  have eq : fromFp2 (toFp2 (inputs a i)) = inputs a i :=
    Prod.ext ((fromFp_toFp _).trans (Nat.mod_eq_of_lt (valid i.1 i.2).1))
      ((fromFp_toFp _).trans (Nat.mod_eq_of_lt (valid i.1 i.2).2))
  apply eq.symm.trans
  rcases i with ⟨b, j⟩
  fin_cases b <;> fin_cases j <;> rfl

private def combine (x : Fp12) (p : Fp6) : Fp12 :=
  let a := x.c0.mulBy01 p.c0 p.c1
  let b := x.c1.mulBy01 p.c0 p.c1
  ⟨⟨a.c0 + (x.c1.c1 * p.c2).mulByOnePlusI, a.c1 + (x.c1.c2 * p.c2).mulByOnePlusI,
    a.c2 + x.c1.c0 * p.c2⟩,
   ⟨b.c0 + (x.c0.c2 * p.c2).mulByOnePlusI, b.c1 + x.c0.c0 * p.c2, b.c2 + x.c0.c1 * p.c2⟩⟩

set_option maxHeartbeats 5000000 in
private theorem formula (x : Fp12) (p : Fp6) :
    Fp12.mul x (sparse p) = combine x p := by
  unfold sparse
  rw [BlsFp12MulLine.sparse_product]
  apply Fp12.ext <;> apply Fp6.ext <;>
    simp only [combine, Fp6.mulBy01, Fp6.mulBy1, Fp6.mulByV, Fp6.add_c0, Fp6.add_c1,
      Fp6.add_c2, Fp6.sub_c0, Fp6.sub_c1, Fp6.sub_c2, Fp2.mulByOnePlusI_eq] <;> ring

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 32000 in
private theorem arithmetic (x : Fp12) (p : Fp6) (work : Fin 11 → Option Pair) :
    (runPlan (fun i => fromFp2 (coefficient x p i)) work plan).bind outputs =
      some (fromFp12 (combine x p)) := by
  simp only [combine, Fp6.mulBy01, fromFp12, fromFp6, fp2_add, fp2_mul, fp2_sub, fp2_nonresidue]
  rfl

theorem plan_reference (a : Inputs) (valid : canonicalInputs a) (work : Fin 11 → Option Pair) :
    (runPlan (inputs a) work plan).bind outputs = some (reference a) := by
  rw [decoded a valid, arithmetic, reference, formula]

end Crypto.BlsFp12MulLineStandard
