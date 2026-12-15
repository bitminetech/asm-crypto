import Proofs.BlsFinalExponentiation.Arithmetic

namespace Crypto.BlsFinalExponentiation

open EthLib.Cryptography.Bls (Fp12 blsX finalExponentiation)
open Crypto.BlsFp12CyclotomicPow (ValidBase subgroup_powers)

inductive Slot where
  | input | t | m | a | b | c | result
  deriving DecidableEq, Repr

inductive Exponent where
  | x | successor | third
  deriving DecidableEq, Repr

def Exponent.value : Exponent → Nat
  | .x => blsX
  | .successor => blsX + 1
  | .third => (blsX + 1) / 3

def Exponent.offset : Exponent → Nat
  | .x => 0
  | .successor => 8
  | .third => 16

inductive Op where
  | inverse | conjugate | multiply (rhs : Slot) | frobenius | power (e : Exponent)
  deriving DecidableEq, Repr

structure Site where
  op : Op
  src : Slot
  dst : Slot
  deriving DecidableEq, Repr

def plan : List Site :=
  [⟨.inverse, .input, .t⟩, ⟨.conjugate, .input, .a⟩, ⟨.multiply .t, .a, .b⟩,
   ⟨.frobenius, .b, .a⟩, ⟨.frobenius, .a, .t⟩, ⟨.multiply .b, .t, .m⟩,
   ⟨.power .third, .m, .t⟩, ⟨.power .successor, .t, .a⟩, ⟨.power .x, .a, .t⟩,
   ⟨.conjugate, .t, .b⟩, ⟨.frobenius, .a, .t⟩, ⟨.multiply .b, .t, .a⟩,
   ⟨.power .x, .a, .t⟩, ⟨.power .x, .t, .b⟩, ⟨.frobenius, .a, .t⟩,
   ⟨.frobenius, .t, .c⟩, ⟨.multiply .c, .b, .t⟩, ⟨.conjugate, .a, .b⟩,
   ⟨.multiply .b, .t, .a⟩, ⟨.multiply .m, .a, .result⟩]

inductive Argument where
  | data (s : Slot)
  | exponent (e : Exponent)
  deriving DecidableEq, Repr

def Argument.offset : Argument → Nat
  | .data .t | .data .input | .data .result => 0
  | .data .m => 576
  | .data .a => 1152
  | .data .b => 1728
  | .data .c => 2304
  | .exponent e => e.offset

def Site.arguments (s : Site) : List Argument :=
  match s.op with
  | .multiply r => [.data s.src, .data r, .data s.dst]
  | .power e => [.data s.src, .exponent e, .data s.dst]
  | _ => [.data s.src, .data s.dst]

abbrev Values := Slot → Option Fp12

def initial (f : Fp12) : Values := fun i => if i = .input then some f else none

def Site.eval (s : Site) (v : Values) : Option Fp12 := do
  let x ← v s.src
  match s.op with
  | .inverse => return x.inverse
  | .conjugate => return x.conjugate
  | .multiply r => return x * (← v r)
  | .frobenius => return x.frobenius
  | .power e => return x ^ e.value

def Site.store (s : Site) (v : Values) : Values :=
  fun i => if i = s.dst then s.eval v else v i

def Site.Ready (s : Site) (v : Values) : Prop :=
  s.dst ≠ .input ∧ s.dst ≠ s.src ∧ (v s.src).isSome = true ∧
    match s.op with
    | .multiply r => s.dst ≠ r ∧ (v r).isSome = true
    | .power _ => ∀ a, v s.src = some a → ValidBase a
    | _ => True

inductive Schedule : Values → List Site → Fp12 → Prop where
  | done {v f} (h : v .result = some f) : Schedule v [] f
  | next {v s tail f} (h : s.Ready v) (rest : Schedule (s.store v) tail f) :
      Schedule v (s :: tail) f

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem plan_correct (f : Fp12) : Schedule (initial f) plan (finalExponentiation f) := by
  rw [← schedule_correct]
  have hm := valid_easy f
  have ha := valid_a hm
  have hb := valid_b ha
  unfold plan
  refine .next ⟨by decide, by decide, rfl, True.intro⟩ ?_
  refine .next ⟨by decide, by decide, rfl, True.intro⟩ ?_
  refine .next ⟨by decide, by decide, rfl, ⟨by decide, rfl⟩⟩ ?_
  refine .next ⟨by decide, by decide, rfl, True.intro⟩ ?_
  refine .next ⟨by decide, by decide, rfl, True.intro⟩ ?_
  refine .next ⟨by decide, by decide, rfl, ⟨by decide, rfl⟩⟩ ?_
  refine .next ⟨by decide, by decide, rfl, fun a h => by
    change some (easy f) = some a at h
    exact Option.some.inj h ▸ (hm)⟩ ?_
  refine .next ⟨by decide, by decide, rfl, fun a h => by
    change some (easy f ^ ((blsX + 1) / 3)) = some a at h
    exact Option.some.inj h ▸ (subgroup_powers _ hm _)⟩ ?_
  refine .next ⟨by decide, by decide, rfl, fun a h => by
    change some (stageA (easy f)) = some a at h
    exact Option.some.inj h ▸ (ha)⟩ ?_
  refine .next ⟨by decide, by decide, rfl, True.intro⟩ ?_
  refine .next ⟨by decide, by decide, rfl, True.intro⟩ ?_
  refine .next ⟨by decide, by decide, rfl, ⟨by decide, rfl⟩⟩ ?_
  refine .next ⟨by decide, by decide, rfl, fun a h => by
    change some (stageB (stageA (easy f))) = some a at h
    exact Option.some.inj h ▸ (hb)⟩ ?_
  refine .next ⟨by decide, by decide, rfl, fun a h => by
    change some (stageB (stageA (easy f)) ^ blsX) = some a at h
    exact Option.some.inj h ▸ (subgroup_powers _ hb _)⟩ ?_
  refine .next ⟨by decide, by decide, rfl, True.intro⟩ ?_
  refine .next ⟨by decide, by decide, rfl, True.intro⟩ ?_
  refine .next ⟨by decide, by decide, rfl, ⟨by decide, rfl⟩⟩ ?_
  refine .next ⟨by decide, by decide, rfl, True.intro⟩ ?_
  refine .next ⟨by decide, by decide, rfl, ⟨by decide, rfl⟩⟩ ?_
  refine .next ⟨by decide, by decide, rfl, ⟨by decide, rfl⟩⟩ ?_
  exact .done rfl

#print axioms plan_correct
end Crypto.BlsFinalExponentiation
