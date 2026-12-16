import Proofs.KzgEvaluate.Factors

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate
open Crypto.Kzg.QuotientInDomain (Stream Holds)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (slot residue words)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

structure Accumulator (r : Request) (z a : Fr) (m : Arm64.Memory) (i : Nat)
    (ws ps vs : List Fr) : Prop where
  length : i + ws.length = 4096
  parallel : ps.length = ws.length
  count : vs.length = ws.length
  point : residue m r.z = encodeValue z
  saved : residue m r.result = encodeValue a
  roots : Stream r.roots m i ws
  poly : Stream r.input m i ps
  weights : Stream r.reciprocals m i vs

structure Term (r : Request) (a w p v : Fr) (m n : Arm64.Memory) : Prop where
  point : Holds r.point m n
  roots : Holds r.roots m n
  poly : Holds r.input m n
  weights : Holds r.reciprocals m n
  saved : residue n r.result = encodeValue (a + p*w*v)

variable {r : Request} {z a w p v : Fr} {m n k : Arm64.Memory} {i : Nat} {ws ps vs : List Fr}

theorem Accumulator.index (s : Accumulator r z a m i (w::ws) ps vs) : i < 4096 := by
  have h := s.length
  rw [List.length_cons] at h
  omega

theorem Accumulator.start (initial : r.Canonical m) (len : ws.length = 4096)
    (generated : Stream r.roots n 0 ws)
    (same : ∀ p, r.shared p → n.cells p = m.cells p) (valid : r.Valid)
    (weights : Stream r.reciprocals n 0 (inverses (r.atZ m) ws))
    (cleared : residue n r.result = 0) :
    Accumulator r (r.atZ m) Fr.zero n 0 ws (r.polynomial m)
      (inverses (r.atZ m) ws) := by
  refine ⟨by rw [Nat.zero_add,len],by rw [Request.poly_length,len],
    inverse_length (r.atZ m) ws,?_,cleared.trans BatchInverse.encode_zero.symm,?_,?_,weights⟩
  · exact (BatchInverse.scalar_same valid.z rfl (fun p hp => same p (.inl hp))).trans
      initial.point_eq.symm
  · exact generated
  · have ready : Stream r.input m 0 (r.polynomial m) := by
      unfold QuotientInDomain.Stream
      rw [Request.poly_length,initial.poly_eq]
      rfl
    exact ready.keep valid.poly (by rw [Request.poly_length];exact le_rfl)
      (fun p hp => same p (.inr hp))

theorem Accumulator.next (s : Accumulator r z a m i (w::ws) (p::ps) (v::vs))
    (valid : r.Valid) (step : Term r a w p v m n) :
    Accumulator r z (a + p*w*v) n (i+1) ws ps vs := by
  have len := s.length
  have poly := s.parallel
  have inv := s.count
  simp only [List.length_cons] at len poly inv
  refine ⟨by omega,by omega,by omega,(step.point.residue_eq valid.z rfl).trans s.point,step.saved,
    s.roots.tail.keep valid.roots ?_ step.roots,
    s.poly.tail.keep valid.poly ?_ step.poly,s.weights.tail.keep valid.reciprocals ?_ step.weights⟩
  all_goals change _ ≤ 131072; omega

theorem Accumulator.done (s : Accumulator r z a m 4096 ws ps vs) :
    residue m r.result = encodeValue (sum a ws ps vs) := by
  have len := s.length
  have h : ws = [] := List.length_eq_zero_iff.mp (by omega)
  rw [h,nil]
  exact s.saved

#print axioms Accumulator.next
end Crypto.Kzg.Evaluate
