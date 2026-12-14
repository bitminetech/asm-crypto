import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFp6MulStandard

open Crypto.BlsFp6Mul (Pair add subtract product nonresidue reduced coefficients canonical)
open Crypto.BlsFp6Neg (Element Value)

abbrev Inputs := Bool → Element

def canonicalInputs (a : Inputs) := ∀ b, canonical (a b)
def inputs (a : Inputs) (i : Bool × Fin 3) := coefficients (a i.1) i.2
def reference (a : Inputs) := Crypto.BlsFp6Mul.ethlibReference (a false) (a true)

inductive Operand where
  | input (index : Bool × Fin 3)
  | work (index : Fin 8)
  deriving DecidableEq

inductive Operation where
  | multiply (left right : Operand)
  | add (left right : Operand)
  | subtract (left right : Operand)
  | nonresidue (value : Operand)
  deriving DecidableEq

structure Site where
  output : Fin 8
  operation : Operation
  deriving DecidableEq

/-- The two read-only inputs may overlap. Slots 0 to 4 are stack temporaries,
    and slots 5 to 7 are initialized in the disjoint result area. -/
def plan : List Site :=
  [⟨0, .multiply (.input ⟨false, 0⟩) (.input ⟨true, 0⟩)⟩,
   ⟨1, .multiply (.input ⟨false, 1⟩) (.input ⟨true, 1⟩)⟩,
   ⟨2, .multiply (.input ⟨false, 2⟩) (.input ⟨true, 2⟩)⟩,
   ⟨3, .add (.input ⟨false, 1⟩) (.input ⟨false, 2⟩)⟩,
   ⟨4, .add (.input ⟨true, 1⟩) (.input ⟨true, 2⟩)⟩,
   ⟨5, .multiply (.work 3) (.work 4)⟩,
   ⟨3, .subtract (.work 5) (.work 1)⟩,
   ⟨5, .subtract (.work 3) (.work 2)⟩,
   ⟨3, .nonresidue (.work 5)⟩,
   ⟨5, .add (.work 3) (.work 0)⟩,
   ⟨3, .add (.input ⟨false, 0⟩) (.input ⟨false, 1⟩)⟩,
   ⟨4, .add (.input ⟨true, 0⟩) (.input ⟨true, 1⟩)⟩,
   ⟨6, .multiply (.work 3) (.work 4)⟩,
   ⟨4, .subtract (.work 6) (.work 0)⟩,
   ⟨3, .subtract (.work 4) (.work 1)⟩,
   ⟨4, .nonresidue (.work 2)⟩,
   ⟨6, .add (.work 3) (.work 4)⟩,
   ⟨3, .add (.input ⟨false, 0⟩) (.input ⟨false, 2⟩)⟩,
   ⟨4, .add (.input ⟨true, 0⟩) (.input ⟨true, 2⟩)⟩,
   ⟨7, .multiply (.work 3) (.work 4)⟩,
   ⟨4, .subtract (.work 7) (.work 0)⟩,
   ⟨3, .subtract (.work 4) (.work 2)⟩,
   ⟨7, .add (.work 3) (.work 1)⟩]

def Operand.read (input : Bool × Fin 3 → Pair) (work : Fin 8 → Option Pair) : Operand → Option Pair
  | .input i => some (input i)
  | .work i => work i

def Operation.evaluate (input : Bool × Fin 3 → Pair) (work : Fin 8 → Option Pair) :
    Operation → Option Pair
  | .multiply a b => product <$> a.read input work <*> b.read input work
  | .add a b => Crypto.BlsFp6Mul.add <$> a.read input work <*> b.read input work
  | .subtract a b => Crypto.BlsFp6Mul.subtract <$> a.read input work <*> b.read input work
  | .nonresidue a => Crypto.BlsFp6Mul.nonresidue <$> a.read input work

def runPlan (input : Bool × Fin 3 → Pair) (work : Fin 8 → Option Pair) :
    List Site → Option (Fin 8 → Option Pair)
  | [] => some work
  | site :: rest => do
    let result ← site.operation.evaluate input work
    runPlan input (fun i => if i = site.output then some result else work i) rest

def outputs (work : Fin 8 → Option Pair) : Option Value := do
  let a ← work 5
  let b ← work 6
  let c ← work 7
  pure (a, b, c)

open Crypto.BlsFp6Mul (cross cross_reference product_reference)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
private theorem plan_arithmetic (v : Bool × Fin 3 → Pair) (work : Fin 8 → Option Pair) :
    (runPlan v work plan).bind outputs =
      some (add (nonresidue (cross (v ⟨false, 1⟩) (v ⟨false, 2⟩) (v ⟨true, 1⟩) (v ⟨true, 2⟩))) (product (v ⟨false, 0⟩) (v ⟨true, 0⟩)),
        add (cross (v ⟨false, 0⟩) (v ⟨false, 1⟩) (v ⟨true, 0⟩) (v ⟨true, 1⟩)) (nonresidue (product (v ⟨false, 2⟩) (v ⟨true, 2⟩))),
        add (cross (v ⟨false, 0⟩) (v ⟨false, 2⟩) (v ⟨true, 0⟩) (v ⟨true, 2⟩)) (product (v ⟨false, 1⟩) (v ⟨true, 1⟩))) := by
  rfl

theorem plan_reference (a : Inputs) (valid : canonicalInputs a) (work : Fin 8 → Option Pair) :
    (runPlan (inputs a) work plan).bind outputs = some (reference a) := by
  unfold reference
  rw [plan_arithmetic, Crypto.BlsFp6Mul.ethlib_agreement _ _ (valid false) (valid true)]
  simp only [inputs, cross_reference, coefficients, product_reference, Crypto.BlsFp6Mul.reference]
  rw [Crypto.BlsFp6Mul.add_comm (nonresidue _) (Crypto.BlsFp2Mul.reference (a false).c0 (a true).c0)]
  have reorder (x y z : Pair) : add (add x y) z = add (add x z) y := by
    rw [Crypto.BlsFp6Mul.add_assoc x y z, Crypto.BlsFp6Mul.add_comm y z, ← Crypto.BlsFp6Mul.add_assoc x z y]
  rw [reorder (Crypto.BlsFp2Mul.reference (a false).c0 (a true).c2)]

end Crypto.BlsFp6MulStandard
