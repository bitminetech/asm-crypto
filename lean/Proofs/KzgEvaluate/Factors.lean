import Proofs.KzgEvaluate.Request
import Proofs.KzgQuotientInDomain.Stream

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate
open Crypto.Kzg.QuotientInDomain (domain domain_length Stream Holds Prefix Generated values)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (slot residue words)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)

structure Pending (r : Request) (z : Fr) (m : Arm64.Memory) (i : Nat) (ws : List Fr) : Prop where
  length : i + ws.length = 4096
  point : residue m r.z = encodeValue z
  input : Stream r.roots m i ws

structure Filled (r : Request) (z : Fr) (m n : Arm64.Memory) (i : Nat) (ws : List Fr) : Prop where
  prior : Prefix r.factors i m n
  output : Stream r.factors n i (denominators z ws)
  roots : Holds r.roots m n
  shared : ∀ p, r.shared p → n.cells p = m.cells p

structure FactorStep (r : Request) (z w : Fr) (m n : Arm64.Memory) (i : Nat) : Prop where
  point : Holds r.point m n
  roots : Holds r.roots m n
  prior : Prefix r.factors i m n
  product : residue n (slot r.factors i).base = encodeValue (denom z w)
  shared : ∀ p, r.shared p → n.cells p = m.cells p

variable {r : Request} {z w : Fr} {m n k : Arm64.Memory} {i : Nat} {ws : List Fr}

theorem Pending.start (ok : r.Canonical m) (h : Generated r.roots m) :
    Pending r (r.atZ m) m 0 domain := by
  refine ⟨by rw [Nat.zero_add,domain_length],ok.point_eq.symm,?_⟩
  unfold QuotientInDomain.Stream
  rw [domain_length]
  exact values h

theorem Pending.index (s : Pending r z m i (w::ws)) : i < 4096 := by
  have h := s.length
  rw [List.length_cons] at h
  omega

theorem Pending.next (s : Pending r z m i (w::ws)) (v : r.Valid)
    (step : FactorStep r z w m n i) : Pending r z n (i+1) ws := by
  have len := s.length
  rw [List.length_cons] at len
  refine ⟨by omega,(step.point.residue_eq v.z rfl).trans s.point,
    s.input.tail.keep v.roots ?_ step.roots⟩
  change 32*(i+1+ws.length) ≤ 131072
  omega

theorem Filled.nil (m : Arm64.Memory) (r : Request) (z : Fr) (i : Nat) :
    Filled r z m m i [] := ⟨fun _ _ => rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Filled.cons (h : Filled r z n k (i+1) ws) (s : FactorStep r z w m n i) :
    Filled r z m k i (w::ws) :=
  ⟨h.prior.cons s.prior,h.output.finish h.prior s.product,s.roots.trans h.roots,
    fun p hp => (h.shared p hp).trans (s.shared p hp)⟩

def batchCall (r : Request) (count : Address) : BatchInverse.Request :=
  ⟨⟨r.factors.base,count,r.reciprocals.base⟩,4096⟩

theorem Filled.inputs (f : Filled r z m n 0 ws) (length : ws.length = 4096) (p : Address) :
    (batchCall r p).inputs n = (denominators z ws).map encodeValue := by
  have e := f.output
  unfold QuotientInDomain.Stream at e
  rw [show (denominators z ws).length = 4096 by rw [denominators,List.length_map,length]] at e
  exact e

theorem Filled.canonical (f : Filled r z m n 0 ws) (length : ws.length = 4096) (p : Address) :
    (batchCall r p).Canonical n := by
  intro x hx
  rw [f.inputs length] at hx
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  exact encoded_canonical u

theorem Filled.inverted (f : Filled r z m n 0 ws) (length : ws.length = 4096) (p : Address)
    (out : (batchCall r p).outputs k = BatchInverse.reference ((batchCall r p).inputs n)) :
    Stream r.reciprocals k 0 (inverses z ws) := by
  rw [f.inputs length,batch] at out
  unfold QuotientInDomain.Stream
  rw [inverse_length,length]
  exact out

#print axioms Filled.inverted
end Crypto.Kzg.Evaluate
