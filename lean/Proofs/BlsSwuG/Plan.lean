import Reference.BlsSwuG
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsSwuG

open Crypto.BlsFp6Mul (Pair add product reduced fromFp2 toFp2 fp2_add fp2_mul fromFp_toFp)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime)

inductive Parameter where
  | x | a | b
  deriving DecidableEq

def Parameter.table : Parameter → Bool
  | .x => false
  | .a | .b => true

abbrev Inputs := Parameter → Pair

def canonicalInputs (v : Inputs) : Prop :=
  (∀ i, reduced (v i)) ∧ v .a = fromFp2 Aprime ∧ v .b = fromFp2 Bprime

def inputs (v : Inputs) := v
def reference (v : Inputs) := referenceValue (v .x)

inductive Operand where
  | input (index : Parameter)
  | work (index : Fin 3)
  deriving DecidableEq

inductive Operation where
  | multiply (left right : Operand)
  | add (left right : Operand)
  deriving DecidableEq

structure Site where
  output : Fin 3
  operation : Operation
  deriving DecidableEq

/-- Slots zero and one are separate 96-byte stack temporaries.
    The exclusive destination holds the cube until the first addition. -/
def plan : List Site :=
  [⟨0, .multiply (.input .x) (.input .x)⟩,
   ⟨2, .multiply (.work 0) (.input .x)⟩,
   ⟨0, .multiply (.input .a) (.input .x)⟩,
   ⟨1, .add (.work 2) (.work 0)⟩,
   ⟨2, .add (.work 1) (.input .b)⟩]

def Operand.read (input : Parameter → Pair) (work : Fin 3 → Option Pair) : Operand → Option Pair
  | .input i => some (input i)
  | .work i => work i

def Operation.evaluate (input : Parameter → Pair) (work : Fin 3 → Option Pair) :
    Operation → Option Pair
  | .multiply a b => product <$> a.read input work <*> b.read input work
  | .add a b => Crypto.BlsFp6Mul.add <$> a.read input work <*> b.read input work

def runPlan (input : Parameter → Pair) (work : Fin 3 → Option Pair) :
    List Site → Option (Fin 3 → Option Pair)
  | [] => some work
  | site :: rest => do
    let result ← site.operation.evaluate input work
    runPlan input (fun i => if i = site.output then some result else work i) rest

def outputs (work : Fin 3 → Option Pair) := work 2

theorem plan_reference (a : Inputs) (valid : canonicalInputs a) (work : Fin 3 → Option Pair) :
    (runPlan (inputs a) work plan).bind outputs = some (reference a) := by
  have decode : fromFp2 (toFp2 (a .x)) = a .x :=
    Prod.ext ((fromFp_toFp _).trans (Nat.mod_eq_of_lt (valid.1 .x).1))
      ((fromFp_toFp _).trans (Nat.mod_eq_of_lt (valid.1 .x).2))
  change some (add (add (product (product (a .x) (a .x)) (a .x)) (product (a .a) (a .x))) (a .b)) = _
  simp only [reference, referenceValue, curveValue, fp2_add, fp2_mul, decode, valid.2.1, valid.2.2]

end Crypto.BlsSwuG
