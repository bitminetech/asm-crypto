import Proofs.KzgEvaluate.Constants

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate
open Crypto.Kzg.BatchInverse (slot residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.QuotientInDomain (Stream Holds Generated domain domain_length values)
open EthLib.Cryptography.Bls (Fr)

/-- The points still to be examined and their corresponding coefficients.
    The search order is significant for EthLib's first-match rule. -/
structure Search (r : Request) (m : Arm64.Memory) (z : Fr) (i : Nat) (ws ps : List Fr) : Prop where
  length : i + ws.length = 4096
  aligned : ps.length = ws.length
  point : residue m r.z = encodeValue z
  roots : Stream r.roots m i ws
  poly : Stream r.input m i ps

variable {r : Request} {m n : Arm64.Memory} {z w p : Fr} {i : Nat} {ws ps : List Fr}

theorem Search.start (ok : r.Canonical m) (gen : Generated r.roots m) :
    Search r m (r.atZ m) 0 domain (r.polynomial m) := by
  refine ⟨by rw [Nat.zero_add,domain_length],(r.poly_length m).trans domain_length.symm,
    ok.point_eq.symm,?_,?_⟩
  · unfold QuotientInDomain.Stream
    rw [domain_length]
    exact values gen
  · unfold QuotientInDomain.Stream
    rw [Request.poly_length,ok.poly_eq]
    rfl

theorem Search.index (s : Search r m z i (w::ws) ps) : i < 4096 := by
  have h := s.length
  rw [List.length_cons] at h
  omega

def matchAt (r : Request) (m : Arm64.Memory) (i : Nat) :=
  residue m (slot r.roots i).base = residue m r.z

theorem Search.test (s : Search r m z i (w::ws) ps) :
    matchAt r m i ↔ encodeValue w = encodeValue z := by
  rw [matchAt,s.roots.head,s.point]

theorem Search.matching (s : Search r m z i (w::ws) (p::ps)) (eq : matchAt r m i) :
    lookup z (w::ws) (p::ps) = some (p,w) ∧ residue m (slot r.input i).base = encodeValue p :=
  ⟨hit _ _ _ _ _ (s.test.mp eq),s.poly.head⟩

theorem Search.advance (s : Search r m z i (w::ws) (p::ps)) (ne : ¬matchAt r m i)
    (v : r.Valid) (same : ∀ q, r.live q → n.cells q = m.cells q) :
    lookup z (w::ws) (p::ps) = lookup z ws ps ∧ Search r n z (i+1) ws ps := by
  have len := s.length
  rw [List.length_cons] at len
  have size := Nat.succ.inj s.aligned
  have stable : Holds r.point m n := fun q hq => same q (.inl (.inl hq))
  refine ⟨miss _ _ _ _ _ (mt s.test.mpr ne),by omega,size,
    (stable.residue_eq v.z rfl).trans s.point,
    s.roots.tail.keep v.roots ?_ (fun q hq => same q (.inr (.inl (v.rootPart q hq)))),
    s.poly.tail.keep v.poly ?_ (fun q hq => same q (.inl (.inr hq)))⟩
  all_goals change _ ≤ 131072;omega

theorem Search.exhausted (s : Search r m z 4096 ws ps) : lookup z ws ps = none := by
  have h := s.length
  have empty : ws = [] := List.length_eq_zero_iff.mp (by omega)
  simp [lookup,empty]

theorem Request.answer_hit {y d : Fr}
    (ok : lookup (r.atZ m) domain (r.polynomial m) = some (y,d)) :
    r.answer m = y := by
  rw [Request.answer,evaluate,ok]

theorem Request.answer_miss
    (ok : lookup (r.atZ m) domain (r.polynomial m) = none) :
    r.answer m = finish (r.atZ m) (sum Fr.zero domain (r.polynomial m) (inverses (r.atZ m) domain)) := by
  rw [Request.answer,evaluate,ok]

#print axioms Search.advance
end Crypto.Kzg.Evaluate
