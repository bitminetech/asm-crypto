import Proofs.BlsClearCofactor.Memory

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

namespace Crypto.BlsClearCofactor

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 blsX)
open EthLib.Cryptography.Bls.HashToCurve (c1Psi c2Psi c1Psi2 psi psi2 mulNegX clearCofactor)
open Crypto.BlsG2Mul (Valid toPoint twist two_ne)
open Crypto.BlsG2MulNegX (positive negative)

/-- Each work slot holds a full 288-byte Jacobian point. -/
inductive Slot where
  | input | result | t1 | t2 | t3 | t4 | t5
  deriving DecidableEq, Repr

inductive Callee where
  | signed | psi | double | psi2 | neg | add
  deriving DecidableEq, Repr

/-- Slots are listed in physical argument order. Only psi2 updates its argument. -/
inductive Op where
  | signed (src pos neg : Slot)
  | psi (src dst : Slot)
  | double (src dst : Slot)
  | psi2 (point : Slot)
  | neg (src dst : Slot)
  | add (left right dst : Slot)
  deriving DecidableEq, Repr

open Slot

def plan : List Op := [
  .signed input result t1,
  .psi input t2,
  .double input t3,
  .psi2 t3,
  .neg t2 t4,
  .add t3 t4 t5,
  .add t1 t2 t3,
  .signed t3 t1 t4,
  .add t5 t4 t2,
  .add t2 result t3,
  .neg input t4,
  .add t3 t4 result]

abbrev Site := Fin 12
def op (i : Site) := plan[i.val]'i.isLt

def Op.callee : Op → Callee
  | .signed .. => .signed
  | .psi .. => .psi
  | .double .. => .double
  | .psi2 .. => .psi2
  | .neg .. => .neg
  | .add .. => .add

def Op.src : Op → Slot
  | .signed a _ _ | .psi a _ | .double a _ | .psi2 a | .neg a _ | .add a _ _ => a

def Op.dst : Op → Slot
  | .signed _ _ d | .psi _ d | .double _ d | .psi2 d | .neg _ d | .add _ _ d => d

def Op.writes (o : Op) (i : Slot) : Bool :=
  match o with
  | .signed _ u d => i == u || i == d
  | _ => i == o.dst

def Op.legal : Op → Bool
  | .signed a u d => a != u && a != d && u != d && u != input && d != input
  | .add a b d => a != d && b != d && d != input
  | .psi a d | .neg a d | .double a d => a != d && d != input
  | .psi2 d => d != input

def Op.ready (o : Op) (live : Slot → Bool) :=
  live o.src && match o with | .add _ b _ => live b | _ => true

def initialized : Nat → Slot → Bool
  | 0, i => i == input
  | n+1, i => (plan[n]?.any (·.writes i)) || initialized n i

theorem checked : ∀ i : Site, (op i).legal = true ∧ (op i).ready (initialized i.val) = true := by
  decide +kernel

abbrev Bank := Slot → G2

def Op.value (o : Op) (v : Bank) (i : Slot) : G2 :=
  match o with
  | .signed a u _ => if i = u then positive (v a) else negative (v a)
  | .psi a _ => G2.psi (v a)
  | .double a _ => G1.double (v a)
  | .psi2 a => EthLib.Cryptography.Bls.HashToCurve.psi2 (v a)
  | .neg a _ => G1.neg (v a)
  | .add a b _ => G1.add (v a) (v b)

def contents (p : G2) : Nat → Bank
  | 0 => fun _ => p
  | n+1 => fun i =>
      let v := contents p n
      match plan[n]? with
      | none => v i
      | some o => if o.writes i then o.value v i else v i

theorem init_next (n : Site) (i : Slot) :
    initialized (n.val+1) i = ((op n).writes i || initialized n.val i) := by
  rw [initialized,List.getElem?_eq_getElem (show n.val < plan.length from n.isLt)]
  rfl

theorem next_value (p : G2) (n : Site) (i : Slot) :
    contents p (n.val+1) i =
      if (op n).writes i then (op n).value (contents p n.val) i else contents p n.val i := by
  rw [contents,List.getElem?_eq_getElem (show n.val < plan.length from n.isLt)]
  rfl

attribute [local irreducible] positive negative G1.add G1.double G1.neg G2.psi psi2

theorem final_value (p : G2) : contents p 12 result = reference p := by
  simp (config := {decide := true}) [contents,plan,Op.writes,Op.value,Op.dst,reference]

#print axioms checked
#print axioms final_value
end Crypto.BlsClearCofactor
