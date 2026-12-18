import Reference.BlsMiller
import Proofs.BlsG2Double.Curve
import Proofs.BlsG2Double.Plan
import Reference.BlsFp2MulFp
import Reference.BlsFp2Neg

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

namespace Crypto.BlsMiller

open EthLib.Cryptography.Bls (Fp Fp2 G2)
open EthLib.Cryptography.Fp2 (ofFp)
open BlsG2Double (Pair)
open BlsFpNeg (modulus)
open BlsFp6Mul (fromFp fromFp2)
open BlsG1Double (Operation)

/-- The first three slots are the mutable point, followed by Q, the
    three line outputs, and the eight private coefficient slots. -/
inductive Slot where
  | x | y | z | qx | qy | c0 | c2 | c3
  | w0 | w1 | w2 | w3 | w4 | w5 | w6 | w7
  deriving DecidableEq, Repr

inductive Op where
  | add | sub | mul | square | neg | scaleX | scaleY
  deriving DecidableEq

structure Stage where
  op : Op
  left : Slot
  right : Slot
  out : Slot

def Stage.fresh (s : Stage) : Bool :=
  decide (s.out ≠ s.left ∧ s.out ≠ s.right ∧ s.out ≠ .qx ∧ s.out ≠ .qy)

def Stage.available (s : Stage) (ready : Slot → Bool) : Bool :=
  s.fresh && ready s.left && ready s.right

def check : List Stage → (Slot → Bool) → (Slot → Bool) → Bool
  | [], ready, need => [Slot.x, .y, .z, .c0, .c2, .c3].all fun k => !need k || ready k
  | s :: tail, ready, need =>
    s.available ready && check tail (fun k => k == s.out || ready k) need

def initialized (addition : Bool) : Slot → Bool
  | .x | .y | .z => true
  | .qx | .qy => addition
  | _ => false

def execute {α : Type} (eval : Op → α → α → α) :
    List Stage → (Slot → Option α) → Option (Slot → Option α)
  | [], mem => some mem
  | h :: tail, mem => do
    let a ← mem h.left
    let b ← mem h.right
    execute eval tail (fun k => if k = h.out then some (eval h.op a b) else mem k)

def field (xp yp : Fp) : Op → Fp2 → Fp2 → Fp2
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .square => fun a _ => a * a
  | .neg => fun a _ => -a
  | .scaleX => fun a _ => a * ofFp xp
  | .scaleY => fun a _ => a * ofFp yp

def scale (a : Pair) (k : Nat) : Pair :=
  (BlsFpMul.referenceValue a.1 k, BlsFpMul.referenceValue a.2 k)

def negate (a : Pair) : Pair := ((modulus - a.1) % modulus, (modulus - a.2) % modulus)

def residue (xp yp : Nat) : Op → Pair → Pair → Pair
  | .add => BlsG2Double.residue .add
  | .sub => BlsG2Double.residue .sub
  | .mul => BlsG2Double.residue .mul
  | .square => fun a _ => BlsG2Double.residue .mul a a
  | .neg => fun a _ => negate a
  | .scaleX => fun a _ => scale a xp
  | .scaleY => fun a _ => scale a yp

theorem scalar_product (a : Fp2) (x : Fp) : fromFp2 (a * ofFp x) = scale (fromFp2 a) (fromFp x) := by
  have first : (a * ofFp x).c0 = a.c0 * x := by simp
  have second : (a * ofFp x).c1 = a.c1 * x := by simp
  unfold fromFp2
  rw [first, second]
  exact Prod.ext (Operation.field_residue .mul a.c0 x) (Operation.field_residue .mul a.c1 x)

theorem negative (a : Fp2) : fromFp2 (-a) = negate (fromFp2 a) := by
  have coeff (x : Fp) : fromFp (-x) = (modulus - fromFp x) % modulus := by
    have h := Operation.field_residue .sub 0 x
    change fromFp (0 - x) = (fromFp 0 + modulus - fromFp x) % modulus at h
    rw [zero_sub, show fromFp 0 = 0 from rfl, Nat.zero_add] at h
    exact h
  exact Prod.ext (coeff a.c0) (coeff a.c1)

theorem op_compat (xp yp : Fp) (op : Op) (a b : Fp2) :
    fromFp2 (field xp yp op a b) = residue (fromFp xp) (fromFp yp) op (fromFp2 a) (fromFp2 b) := by
  cases op with
  | add => exact BlsG2Double.operation_compat .add a b
  | sub => exact BlsG2Double.operation_compat .sub a b
  | mul => exact BlsG2Double.operation_compat .mul a b
  | square => exact BlsG2Double.operation_compat .mul a a
  | neg => exact negative a
  | scaleX => exact scalar_product a xp
  | scaleY => exact scalar_product a yp

def encode (f : Slot → Option Fp2) (k : Slot) := (f k).map fromFp2

theorem map_plan (xp yp : Fp) (ops : List Stage) (m : Slot → Option Fp2) :
    execute (residue (fromFp xp) (fromFp yp)) ops (encode m) =
      (execute (field xp yp) ops m).map encode := by
  induction ops generalizing m with
  | nil => rfl
  | cons s tail ih =>
    rw [execute, execute]
    simp only [encode]
    cases a : m s.left <;> cases b : m s.right <;> try rfl
    rename_i x y
    let next := fun k => if k = s.out then some (field xp yp s.op x y) else m k
    have same : (fun k => if k = s.out then
        some (residue (fromFp xp) (fromFp yp) s.op (fromFp2 x) (fromFp2 y)) else encode m k) =
        encode next := by
      funext k
      by_cases h : k = s.out <;> simp only [encode, next, h, ↓reduceIte, Option.map_some, op_compat]
    exact (congrArg (execute (residue (fromFp xp) (fromFp yp)) tail) same).trans (ih next)

def before (t : G2) (q : Option (Fp2 × Fp2)) : Slot → Option Fp2
  | .x => some t.x
  | .y => some t.y
  | .z => some t.z
  | .qx => q.map Prod.fst
  | .qy => q.map Prod.snd
  | _ => none

def readLine {α : Type} (m : Slot → Option α) : Option (α × α × α) := do
  return (← m .c0, ← m .c2, ← m .c3)

def readState {α : Type} (last : Slot) (m : Slot → Option α) : Option (α × α × α) := do
  return (← m .x, ← m .y, ← m last)

theorem scale_reference (a : BlsFp2Add.Element) (k : BlsFpNeg.FieldElement) :
    scale (BlsG2Double.representative a) (EthLib.Base.ByteOrder.ofLE k) = BlsFp2MulFp.reference a k := rfl

theorem neg_reference (a : BlsFp2Add.Element) :
    negate (BlsG2Double.representative a) = BlsFp2Neg.reference a := rfl

#print axioms scalar_product
#print axioms negative
#print axioms op_compat
#print axioms map_plan
#print axioms scale_reference
#print axioms neg_reference

end Crypto.BlsMiller
