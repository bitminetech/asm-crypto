import Reference.BlsFp6Inverse
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFp6Inverse

open Crypto.BlsFp6Mul (Pair add subtract product nonresidue reduced coefficients canonical
  toFp fromFp toFp2 fromFp2 toFp6 fromFp6)
open Crypto.BlsFp6Neg (Element Value)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (toLE ofLE)
open EthLib.Cryptography.Bls (Fp Fp2 Fp6)

def invert (a : Pair) : Pair :=
  Crypto.BlsFp2Inverse.reference ⟨toLE 48 a.1, toLE 48 a.2⟩

inductive Operand where
  | input (index : Fin 3)
  | work (index : Fin 8)
  deriving DecidableEq

inductive Operation where
  | square (value : Operand)
  | multiply (left right : Operand)
  | add (left right : Operand)
  | subtract (left right : Operand)
  | nonresidue (value : Operand)
  | inverse (value : Operand)
  deriving DecidableEq

structure Site where
  output : Fin 8
  operation : Operation
  deriving DecidableEq

/-- Five stack coefficients and three output coefficients. Slot 5 holds two
    intermediate values. Each is initialized before use and overwritten on return. -/
def plan : List Site :=
  [⟨2, .square (.input 0)⟩,
   ⟨3, .multiply (.input 1) (.input 2)⟩,
   ⟨4, .nonresidue (.work 3)⟩,
   ⟨0, .subtract (.work 2) (.work 4)⟩,
   ⟨2, .square (.input 2)⟩,
   ⟨3, .nonresidue (.work 2)⟩,
   ⟨4, .multiply (.input 0) (.input 1)⟩,
   ⟨1, .subtract (.work 3) (.work 4)⟩,
   ⟨3, .square (.input 1)⟩,
   ⟨4, .multiply (.input 0) (.input 2)⟩,
   ⟨2, .subtract (.work 3) (.work 4)⟩,
   ⟨3, .multiply (.input 0) (.work 0)⟩,
   ⟨5, .multiply (.input 2) (.work 1)⟩,
   ⟨4, .nonresidue (.work 5)⟩,
   ⟨5, .add (.work 3) (.work 4)⟩,
   ⟨3, .multiply (.input 1) (.work 2)⟩,
   ⟨4, .nonresidue (.work 3)⟩,
   ⟨3, .add (.work 5) (.work 4)⟩,
   ⟨4, .inverse (.work 3)⟩,
   ⟨5, .multiply (.work 0) (.work 4)⟩,
   ⟨6, .multiply (.work 1) (.work 4)⟩,
   ⟨7, .multiply (.work 2) (.work 4)⟩]

def Operand.read (input : Fin 3 → Pair) (work : Fin 8 → Option Pair) : Operand → Option Pair
  | .input i => some (input i)
  | .work i => work i

def Operation.evaluate (input : Fin 3 → Pair) (work : Fin 8 → Option Pair) :
    Operation → Option Pair
  | .square a => (fun x => product x x) <$> a.read input work
  | .multiply a b => product <$> a.read input work <*> b.read input work
  | .add a b => Crypto.BlsFp6Mul.add <$> a.read input work <*> b.read input work
  | .subtract a b => Crypto.BlsFp6Mul.subtract <$> a.read input work <*> b.read input work
  | .nonresidue a => Crypto.BlsFp6Mul.nonresidue <$> a.read input work
  | .inverse a => invert <$> a.read input work

def runPlan (input : Fin 3 → Pair) (work : Fin 8 → Option Pair) :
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

private theorem fromFp_injective : Function.Injective fromFp := by
  intro a b equal
  have limbs : a.limbs = b.limbs := EthLib.Cryptography.Montgomery.Limbs.val_injective equal
  cases a
  cases b
  cases limbs
  rfl

private theorem decodedFp (a : Fp) : toFp (fromFp a) = a :=
  fromFp_injective ((Crypto.BlsFp6Mul.fromFp_toFp _).trans (Nat.mod_eq_of_lt a.lt))

private theorem decodedFp2 (a : Fp2) : toFp2 (fromFp2 a) = a := by
  cases a with
  | mk a b =>
    simp only [fromFp2, toFp2, decodedFp]

set_option exponentiation.threshold 384 in
private theorem bytes_value (n : Nat) (bound : n < modulus) : ofLE (toLE 48 n) = n := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt (Nat.lt_trans bound (by decide))

private theorem fp2_inverse (a : Fp2) : invert (fromFp2 a) = fromFp2 a.inverse := by
  unfold invert Crypto.BlsFp2Inverse.reference
  change fromFp2 ((toFp2 (ofLE (toLE 48 (fromFp a.c0)), ofLE (toLE 48 (fromFp a.c1)))).inverse) = _
  rw [bytes_value (fromFp a.c0) a.c0.lt, bytes_value (fromFp a.c1) a.c1.lt]
  change fromFp2 ((toFp2 (fromFp2 a)).inverse) = _
  rw [decodedFp2]

private theorem decode_input (a : Element) (valid : canonical a) :
    ∀ i : Fin 3, fromFp2 ((![ (toFp6 a).c0, (toFp6 a).c1, (toFp6 a).c2 ] : Fin 3 → Fp2) i) =
      coefficients a i := by
  intro i
  have pair (b : Pair) (h : reduced b) : fromFp2 (toFp2 b) = b :=
    Prod.ext ((Crypto.BlsFp6Mul.fromFp_toFp _).trans (Nat.mod_eq_of_lt h.1))
      ((Crypto.BlsFp6Mul.fromFp_toFp _).trans (Nat.mod_eq_of_lt h.2))
  fin_cases i
  · exact pair _ (valid 0)
  · exact pair _ (valid 1)
  · exact pair _ (valid 2)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
private theorem plan_formula (a : Fin 3 → Pair) (work : Fin 8 → Option Pair) :
    (runPlan a work plan).bind outputs =
      let t0 := subtract (product (a 0) (a 0)) (nonresidue (product (a 1) (a 2)))
      let t1 := subtract (nonresidue (product (a 2) (a 2))) (product (a 0) (a 1))
      let t2 := subtract (product (a 1) (a 1)) (product (a 0) (a 2))
      let det := add (add (product (a 0) t0) (nonresidue (product (a 2) t1)))
        (nonresidue (product (a 1) t2))
      some (product t0 (invert det), product t1 (invert det), product t2 (invert det)) := rfl

set_option maxHeartbeats 6000000 in
theorem plan_reference (a : Element) (valid : canonical a) (work : Fin 8 → Option Pair) :
    (runPlan (coefficients a) work plan).bind outputs = some (reference a) := by
  rw [plan_formula]
  unfold reference fromFp6 Fp6.inverse
  simp only [Crypto.BlsFp6Mul.fp2_mul, Crypto.BlsFp6Mul.fp2_sub, Crypto.BlsFp6Mul.fp2_add,
    Crypto.BlsFp6Mul.fp2_nonresidue, ← fp2_inverse]
  rw [← decode_input a valid 0, ← decode_input a valid 1, ← decode_input a valid 2]
  rfl

end Crypto.BlsFp6Inverse
