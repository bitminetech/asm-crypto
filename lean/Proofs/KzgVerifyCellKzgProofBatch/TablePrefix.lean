import Proofs.KzgVerifyCellKzgProofBatch.TableGeometry

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Table
open EthLib.Cryptography.Kzg (KZGCommitment)
open EthLib.Base (distinctPlaces)

/-- The rows already checked and the input row supplying each retained pointer. -/
structure Prefix where
  rows : List KZGCommitment
  origin : Nat → Nat

namespace Prefix

def keys (p : Prefix) := (scan p.rows).1
def places (p : Prefix) := (scan p.rows).2
def size (p : Prefix) := p.rows.length
def index (p : Prefix) (key : KZGCommitment) := Lookup.position p.keys key

def empty : Prefix := ⟨[],fun _ => 0⟩

def push (p : Prefix) (key : KZGCommitment) : Prefix :=
  ⟨p.rows ++ [key],fun i => if i = p.keys.size then p.size else p.origin i⟩

theorem sizes (p : Prefix) : p.keys.size ≤ p.size ∧ p.places.size = p.size := by
  rw [keys,places,size,scan_upstream]
  exact distinct_sizes _

theorem growth (p : Prefix) (key : KZGCommitment) :
    (p.push key).keys = (if p.index key = p.keys.size then p.keys.push key else p.keys) ∧
    (p.push key).places = p.places.push (p.index key) ∧ (p.push key).size = p.size + 1 := by
  have step : scan (p.rows ++ [key]) = scanStep (p.keys,p.places) key := by
    simp [scan,keys,places,List.foldl_append]
  rw [Lookup.step] at step
  simp only [push,keys,places,size,step,index,List.length_append,List.length_singleton]
  exact ⟨trivial,trivial,trivial⟩

structure Valid (p : Prefix) (v : Input) : Prop where
  count : p.size ≤ v.commitments.size
  source : ∀ (i : Nat) (hi : i < p.keys.size), p.origin i < p.size ∧
    ∃ h : p.origin i < v.commitments.size, v.commitments[p.origin i] = p.keys[i].bytes

theorem empty_valid (v : Input) : empty.Valid v := by
  refine ⟨Nat.zero_le _,?_⟩
  intro i lt
  exact (Nat.not_lt_zero i lt).elim

variable {p : Prefix} {v : Input} {key : KZGCommitment}

theorem Valid.push (h : p.Valid v) (lt : p.size < v.commitments.size)
    (b : v.commitments[p.size] = key.bytes) : (p.push key).Valid v := by
  obtain ⟨keys,_,size⟩ := p.growth key
  constructor
  · rw [size]
    exact lt
  intro i hi
  rw [size]
  by_cases prev : i < p.keys.size
  · have e : (p.push key).keys[i] = p.keys[i] := by
      simp only [keys]
      split
      · exact Array.getElem_push_lt prev
      · rfl
    have loc : (p.push key).origin i = p.origin i := by simp [Prefix.push,prev.ne]
    obtain ⟨earlier,hv,ok⟩ := h.source i prev
    rw [loc,e]
    exact ⟨Nat.lt_succ_of_lt earlier,hv,ok⟩
  · have inserted : p.index key = p.keys.size := by
      by_contra ne
      rw [keys,if_neg ne] at hi
      exact prev hi
    rw [if_pos inserted] at keys
    have eq : i = p.keys.size := by
      rw [keys,Array.size_push] at hi
      omega
    subst i
    have e : (p.push key).keys[p.keys.size] = key := by simp [keys]
    rw [e]
    simpa only [Prefix.push,if_true] using And.intro (Nat.lt_succ_self p.size)
      (show ∃ h : p.size < v.commitments.size, v.commitments[p.size] = key.bytes from ⟨lt,b⟩)

#print axioms growth
#print axioms Valid.push
end Prefix
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
