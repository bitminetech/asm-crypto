import Proofs.BlsFp6Mul.Arithmetic

namespace Crypto.BlsFp6Mul

inductive Operand where
  | left (index : Fin 3)
  | right (index : Fin 3)
  | scratch (index : Fin 8)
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

/-- Flow of the wrapper's temporary Fp2 values, indexed by 96-byte stack slots. -/
def plan : List Site :=
  [⟨0, .multiply (.left 0) (.right 0)⟩, ⟨1, .multiply (.left 1) (.right 1)⟩,
   ⟨2, .multiply (.left 2) (.right 2)⟩,
   ⟨3, .add (.left 1) (.left 2)⟩, ⟨4, .add (.right 1) (.right 2)⟩,
   ⟨5, .multiply (.scratch 3) (.scratch 4)⟩,
   ⟨5, .subtract (.scratch 5) (.scratch 1)⟩, ⟨5, .subtract (.scratch 5) (.scratch 2)⟩,
   ⟨5, .nonresidue (.scratch 5)⟩, ⟨5, .add (.scratch 5) (.scratch 0)⟩,
   ⟨3, .add (.left 0) (.left 1)⟩, ⟨4, .add (.right 0) (.right 1)⟩,
   ⟨6, .multiply (.scratch 3) (.scratch 4)⟩,
   ⟨6, .subtract (.scratch 6) (.scratch 0)⟩, ⟨6, .subtract (.scratch 6) (.scratch 1)⟩,
   ⟨4, .nonresidue (.scratch 2)⟩, ⟨6, .add (.scratch 6) (.scratch 4)⟩,
   ⟨3, .add (.left 0) (.left 2)⟩, ⟨4, .add (.right 0) (.right 2)⟩,
   ⟨7, .multiply (.scratch 3) (.scratch 4)⟩,
   ⟨7, .subtract (.scratch 7) (.scratch 0)⟩, ⟨7, .subtract (.scratch 7) (.scratch 2)⟩,
   ⟨7, .add (.scratch 7) (.scratch 1)⟩]

def Operand.read (left right : Fin 3 → Pair) (work : Fin 8 → Option Pair) : Operand → Option Pair
  | .left i => some (left i)
  | .right i => some (right i)
  | .scratch i => work i

def Operation.evaluate (left right : Fin 3 → Pair) (work : Fin 8 → Option Pair) : Operation → Option Pair
  | .multiply a b => product <$> a.read left right work <*> b.read left right work
  | .add a b => Crypto.BlsFp6Mul.add <$> a.read left right work <*> b.read left right work
  | .subtract a b => Crypto.BlsFp6Mul.subtract <$> a.read left right work <*> b.read left right work
  | .nonresidue a => Crypto.BlsFp6Mul.nonresidue <$> a.read left right work

def runPlan (left right : Fin 3 → Pair) (work : Fin 8 → Option Pair) : List Site → Option (Fin 8 → Option Pair)
  | [] => some work
  | site :: rest => do
    let result ← site.operation.evaluate left right work
    runPlan left right (fun i => if i = site.output then some result else work i) rest

def outputs (work : Fin 8 → Option Pair) : Option (Pair × Pair × Pair) :=
  Prod.mk <$> work 5 <*> (Prod.mk <$> work 6 <*> work 7)

theorem add_comm (a b : Pair) : add a b = add b a := by
  simp only [add, Nat.add_comm]

theorem add_assoc (a b c : Pair) : add (add a b) c = add a (add b c) := by
  simp [add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
private theorem plan_arithmetic (a b : Fin 3 → Pair) (work : Fin 8 → Option Pair) :
    (runPlan a b work plan).bind outputs =
      some (add (nonresidue (cross (a 1) (a 2) (b 1) (b 2))) (product (a 0) (b 0)),
        add (cross (a 0) (a 1) (b 0) (b 1)) (nonresidue (product (a 2) (b 2))),
        add (cross (a 0) (a 2) (b 0) (b 2)) (product (a 1) (b 1))) := by
  rfl

def coefficients (a : Crypto.BlsFp6Neg.Element) : Fin 3 → Pair
  | 0 => Crypto.BlsFp6MulV.representative a.c0
  | 1 => Crypto.BlsFp6MulV.representative a.c1
  | 2 => Crypto.BlsFp6MulV.representative a.c2

theorem plan_reference (a b : Crypto.BlsFp6Neg.Element) (work : Fin 8 → Option Pair) :
    (runPlan (coefficients a) (coefficients b) work plan).bind outputs = some (reference a b) := by
  rw [plan_arithmetic]
  simp only [cross_reference, coefficients, product_reference, reference]
  rw [add_comm (nonresidue _) (Crypto.BlsFp2Mul.reference a.c0 b.c0)]
  have reorder (x y z : Pair) : add (add x y) z = add (add x z) y := by
    rw [add_assoc x y z, add_comm y z, ← add_assoc x z y]
  rw [reorder (Crypto.BlsFp2Mul.reference a.c0 b.c2)]

end Crypto.BlsFp6Mul
