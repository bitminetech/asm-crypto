import Proofs.BlsHashToG2Point.Addition

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Address)
open Crypto.BlsG2Mul (Canonical)

inductive Phase where
  | field0 | field1 | field2 | field3 | swu0 | swu1 | iso0 | iso1 | add | clear | success | failure
  deriving DecidableEq

def Phase.remaining : Phase → Nat
  | .field0 => 10
  | .field1 => 9
  | .field2 => 8
  | .field3 => 7
  | .swu0 => 6
  | .swu1 => 5
  | .iso0 => 4
  | .iso1 => 3
  | .add => 2
  | .clear => 1
  | .success | .failure => 0

def acceptsResult {α β : Type} : Except α β → Bool
  | .ok _ => true
  | .error _ => false

def Layout.accepts (l : Layout) (k : Fin 2) : Bool :=
  acceptsResult (simpleSwu (l.param k))

def Phase.advance (l : Layout) : Phase → Phase
  | .field0 => .field1
  | .field1 => .field2
  | .field2 => .field3
  | .field3 => .swu0
  | .swu0 => if l.accepts 0 then .swu1 else .failure
  | .swu1 => if l.accepts 1 then .iso0 else .failure
  | .iso0 => .iso1
  | .iso1 => .add
  | .add => .clear
  | .clear => .success
  | .success => .success
  | .failure => .failure

theorem Phase.decrease (l : Layout) (i : Phase) (live : 0 < i.remaining) :
    (i.advance l).remaining < i.remaining := by
  cases i
  · exact Nat.lt_succ_self 9
  · exact Nat.lt_succ_self 8
  · exact Nat.lt_succ_self 7
  · exact Nat.lt_succ_self 6
  · change remaining (if l.accepts 0 then .swu1 else .failure) < 6
    split <;> decide
  · change remaining (if l.accepts 1 then .iso0 else .failure) < 5
    split <;> decide
  · exact Nat.lt_succ_self 3
  · exact Nat.lt_succ_self 2
  · exact Nat.lt_succ_self 1
  · exact Nat.lt_succ_self 0
  · exact False.elim ((Nat.lt_irrefl 0) live)
  · exact False.elim ((Nat.lt_irrefl 0) live)

def Phase.Data (l : Layout) (m : Arm64.Memory) : Phase → Prop
  | .field0 => Fields l m 0
  | .field1 => Fields l m 1
  | .field2 => Fields l m 2
  | .field3 => Fields l m 3
  | .swu0 => Fields l m 4
  | .swu1 => ∃ a, First l m a
  | .iso0 => ∃ a b, Both l m a b
  | .iso1 => ∃ a b, OneImage l m a b
  | .add => ∃ a b, Images l m a b
  | .clear => ∃ a b, Added l m a b
  | .success => Answer l m 0#64
  | .failure => Answer l m 10#64

def Phase.Input (l : Layout) (m : Arm64.Memory) : Phase → Prop
  | .swu0 => l.ready m 0
  | .swu1 => l.ready m 1
  | .iso0 => Reduced m (l.addr (.xy 0))
  | .iso1 => Reduced m (l.addr (.xy 1))
  | .add => AddInputs l m
  | .clear => Canonical m (l.addr .sum)
  | _ => True

def Phase.Effect (l : Layout) (m n : Arm64.Memory) (code : Address) : Phase → Prop
  | .field0 => Fields l n 1
  | .field1 => Fields l n 2
  | .field2 => Fields l n 3
  | .field3 => Fields l n 4
  | .swu0 => l.swu 0 m n code
  | .swu1 => l.swu 1 m n code
  | .iso0 => l.iso 0 m n
  | .iso1 => l.iso 1 m n
  | .add => l.added m n
  | .clear => l.cleared m n
  | _ => False

def Phase.Branch (l : Layout) (code : Address) : Phase → Prop
  | .swu0 => code = if l.accepts 0 then 0#64 else 10#64
  | .swu1 => code = if l.accepts 1 then 0#64 else 10#64
  | _ => True

variable {l : Layout} {m n : Arm64.Memory} {code : Address} {i : Phase}

theorem Phase.Data.input (d : i.Data l m) : i.Input l m := by
  cases i
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact Fields.ready d 0
  · obtain ⟨_,r⟩ := d; exact r.ready
  · obtain ⟨_,_,r⟩ := d; exact r.left.canonical
  · obtain ⟨_,_,r⟩ := d; exact r.right.canonical
  · obtain ⟨_,_,r⟩ := d; exact r.canonical
  · obtain ⟨_,_,r⟩ := d; exact r.canonical.1
  · exact True.intro
  · exact True.intro

theorem Phase.Data.advance (v : l.Valid) (d : i.Data l m) (r : i.Effect l m n code) :
    i.Branch l code ∧ (i.advance l).Data l n := by
  cases i
  · exact ⟨True.intro,r⟩
  · exact ⟨True.intro,r⟩
  · exact ⟨True.intro,r⟩
  · exact ⟨True.intro,r⟩
  · change Fields l m 4 at d
    change l.swu 0 m n code at r
    change (code = if l.accepts 0 then 0#64 else 10#64) ∧
      (if l.accepts 0 then Phase.swu1 else Phase.failure).Data l n
    cases h : simpleSwu (l.param 0) with
    | error err =>
      have no : l.accepts 0 = false := by unfold Layout.accepts; rw [h]; rfl
      rw [no]
      exact ⟨r.1.error (d.ready 0) h,Answer.first h⟩
    | ok a =>
      have yes : l.accepts 0 = true := by unfold Layout.accepts; rw [h]; rfl
      rw [yes]
      obtain ⟨z,one⟩ := Fields.first v d r h
      exact ⟨z,a,one⟩
  · change l.swu 1 m n code at r
    change (code = if l.accepts 1 then 0#64 else 10#64) ∧
      (if l.accepts 1 then Phase.iso0 else Phase.failure).Data l n
    obtain ⟨a,one⟩ := d
    cases h : simpleSwu (l.param 1) with
    | error err =>
      have no : l.accepts 1 = false := by unfold Layout.accepts; rw [h]; rfl
      rw [no]
      exact ⟨r.1.error one.ready h,Answer.second one.hit h⟩
    | ok b =>
      have yes : l.accepts 1 = true := by unfold Layout.accepts; rw [h]; rfl
      rw [yes]
      obtain ⟨z,both⟩ := First.second v one r h
      exact ⟨z,a,b,both⟩
  · obtain ⟨a,b,x⟩ := d
    exact ⟨True.intro,a,b,Both.map v x r⟩
  · obtain ⟨a,b,x⟩ := d
    exact ⟨True.intro,a,b,OneImage.map v x r⟩
  · obtain ⟨a,b,x⟩ := d
    exact ⟨True.intro,a,b,x.add r⟩
  · obtain ⟨_,_,x⟩ := d
    exact ⟨True.intro,x.clear r⟩
  · exact False.elim r
  · exact False.elim r

#print axioms Phase.decrease
#print axioms Phase.Data.input
#print axioms Phase.Data.advance

end Crypto.BlsHashToG2Point
