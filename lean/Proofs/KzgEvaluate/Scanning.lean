import Proofs.KzgEvaluate.Search
import Proofs.KzgEvaluate.Reset

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate
open Crypto.Kzg.BatchInverse (slot residue Stack Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.QuotientInDomain (Holds Generated domain domain_length values)
open EthLib.Cryptography.Bls (Fr)

structure Scanning (r : Request) (old m : Arm64.Memory) (i : Nat) (ws ps : List Fr) : Prop where
  canonical : r.Canonical old
  shared : ∀ q, r.shared q → m.cells q = old.cells q
  generated : Generated r.roots m
  search : Search r m (r.atZ old) i ws ps
  lookupEq : lookup (r.atZ old) domain (r.polynomial old) = lookup (r.atZ old) ws ps

variable {r : Request} {old m n : Arm64.Memory} {i : Nat} {ws ps : List Fr} {w p : Fr} {f : Stack}

theorem Scanning.start (ok : r.Canonical old) (v : r.Valid)
    (shared : ∀ q, r.shared q → m.cells q = old.cells q) (gen : Generated r.roots m) :
    Scanning r old m 0 domain (r.polynomial old) := by
  refine ⟨ok,shared,gen,⟨by rw [Nat.zero_add,domain_length],(r.poly_length old).trans domain_length.symm,
    ?_,?_,?_⟩,rfl⟩
  · have same : Holds r.point old m := fun q hq => shared q (.inl hq)
    exact (same.residue_eq v.z rfl).trans ok.point_eq.symm
  · unfold QuotientInDomain.Stream
    rw [domain_length]
    exact values gen
  · have src : QuotientInDomain.Stream r.input old 0 (r.polynomial old) := by
      unfold QuotientInDomain.Stream
      rw [Request.poly_length,ok.poly_eq]
      rfl
    exact src.keep v.poly (by rw [Request.poly_length];exact le_rfl) (fun q hq => shared q (.inr hq))

theorem Scanning.head (s : Scanning r old m i (w::ws) ps) : ∃ p tail, ps = p::tail := by
  have h := s.search.aligned
  cases ps with
  | nil => simp at h
  | cons p tail => exact ⟨_,_,rfl⟩

theorem Scanning.found (s : Scanning r old m i (w::ws) (p::ps)) (eq : matchAt r m i) :
    residue m (slot r.input i).base = encodeValue (r.answer old) := by
  obtain ⟨hit,result⟩ := s.search.matching eq
  rw [Request.answer_hit (s.lookupEq.trans hit)]
  exact result

theorem Scanning.next (s : Scanning r old m i (w::ws) (p::ps))
    (ne : ¬matchAt r m i) (l : Layout r f) (same : Outside f.area m n) :
    Scanning r old n (i+1) ws ps := by
  obtain ⟨e,search⟩ := s.search.advance ne l.valid (n := n) (fun q hq => same q (l.apart q hq))
  exact ⟨s.canonical,fun q hq => (same q (l.apart q (.inl hq))).trans (s.shared q hq),
    Generated.keep (r := r) s.generated l.valid (fun q hq => same q (l.apart q (.inr (.inl (l.valid.rootPart q hq))))),
    search,s.lookupEq.trans e⟩

theorem Scanning.done (s : Scanning r old m 4096 ws ps) :
    lookup (r.atZ old) domain (r.polynomial old) = none :=
  s.lookupEq.trans s.search.exhausted

end Crypto.Kzg.Evaluate
