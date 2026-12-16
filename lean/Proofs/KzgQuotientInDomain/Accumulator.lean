import Proofs.KzgQuotientInDomain.Factors

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (slot residue words)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

structure Accumulator (r : Request) (z y a : Fr) (m : Arm64.Memory) (i : Nat)
    (ws ps vs : List Fr) : Prop where
  length : i + ws.length = 4096
  parallel : ps.length = ws.length
  diagonal : List.Forall₂ (compatible z) ws vs
  value : residue m r.y = encodeValue y
  saved : residue m r.result = encodeValue a
  roots : Stream r.roots m i ws
  poly : Stream r.input m i ps
  weights : Stream r.reciprocals m i vs

structure Term (r : Request) (y a w p v : Fr) (m n : Arm64.Memory) : Prop where
  value : Holds r.value m n
  roots : Holds r.roots m n
  poly : Holds r.input m n
  weights : Holds r.reciprocals m n
  saved : residue n r.result = encodeValue (a + ((p-y)*w)*v)

variable {r : Request} {z y a w p v : Fr} {m n k : Arm64.Memory} {i : Nat} {ws ps vs : List Fr}

theorem Accumulator.index (s : Accumulator r z y a m i (w::ws) ps vs) : i < 4096 := by
  have h := s.length
  rw [List.length_cons] at h
  omega

theorem Accumulator.start (initial : r.Canonical m) (len : ws.length = 4096)
    (generated : Stream r.roots n 0 ws)
    (same : ∀ p, r.shared p → n.cells p = m.cells p) (valid : r.Valid)
    (weights : Stream r.reciprocals n 0 (inverses (r.atZ m) ws))
    (cleared : residue n r.result = 0) :
    Accumulator r (r.atZ m) (r.atY m) Fr.zero n 0 ws (r.polynomial m)
      (inverses (r.atZ m) ws) := by
  refine ⟨by rw [Nat.zero_add,len],by rw [Request.poly_length,len],
    diagonal_inverse (r.atZ m) Fr.one ws,?_,cleared.trans BatchInverse.encode_zero.symm,?_,?_,weights⟩
  · exact (BatchInverse.scalar_same valid.y rfl (fun p hp => same p (.inr (.inr hp)))).trans
      initial.value_eq.symm
  · exact generated
  · have ready : Stream r.input m 0 (r.polynomial m) := by
      unfold Stream
      rw [Request.poly_length,initial.poly_eq]
      rfl
    exact ready.keep valid.poly (by rw [Request.poly_length];exact le_rfl)
      (fun p hp => same p (.inr (.inl hp)))

theorem Accumulator.next (s : Accumulator r z y a m i (w::ws) (p::ps) (v::vs))
    (valid : r.Valid) (step : Term r y a w p v m n) :
    Accumulator r z y (a + ((p-y)*w)*v) n (i+1) ws ps vs := by
  have len := s.length
  have poly := s.parallel
  have inv := s.diagonal.length_eq
  simp only [List.length_cons] at len poly inv
  have diag := s.diagonal
  cases diag with
  | cons _ rest =>
    refine ⟨by omega,by omega,rest,(step.value.residue_eq valid.y rfl).trans s.value,step.saved,
      s.roots.tail.keep valid.roots ?_ step.roots,
      s.poly.tail.keep valid.poly ?_ step.poly,s.weights.tail.keep valid.reciprocals ?_ step.weights⟩
    all_goals change _ ≤ 131072; omega

theorem Accumulator.reduce (s : Accumulator r z y a m i (w::ws) (p::ps) (v::vs)) :
    sum z y a (w::ws) (p::ps) (v::vs) = sum z y (a + ((p-y)*w)*v) ws ps vs := by
  cases s.diagonal with
  | cons h _ => exact advance _ _ _ _ _ _ _ _ _ h

theorem Accumulator.done (s : Accumulator r z y a m 4096 ws ps vs) :
    residue m r.result = encodeValue (sum z y a ws ps vs) := by
  have len := s.length
  have h : ws = [] := List.length_eq_zero_iff.mp (by omega)
  rw [h,nil]
  exact s.saved

#print axioms Accumulator.next
end Crypto.Kzg.QuotientInDomain
