import Proofs.KzgProofImpl.Store

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace Crypto.Kzg.ProofImpl

open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.Kzg.BatchInverse (slot residue words words_same Stack)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encoded_canonical decode_encodeValue)
open Crypto.Kzg.QuotientInDomain (Holds Stream Prefix domain domain_length Generated values)
open EthLib.Cryptography.Kzg (TrustedSetup computeQuotientEvalWithinDomain)
open EthLib.Cryptography.Bls (Fr)

variable {r : Request} {st : TrustedSetup} {m n k u : Arm64.Memory} {f : Stack} {a : Region}
    {z y w p x v : Fr} {ws ps vs xs : List Fr} {i : Nat}

open Crypto.Kzg.BatchInverse (flip_disjoint)

structure Pending (r : Request) (z y : Fr) (m : Arm64.Memory) (i : Nat) (ps ws : List Fr) : Prop where
  count : i + ps.length = 4096
  size : i + ws.length = 4096
  point : residue m r.z = encodeValue z
  value : residue m r.y = encodeValue y
  poly : Stream r.input m i ps
  roots : Stream r.roots m i ws

structure Filled (r : Request) (z y : Fr) (m n : Arm64.Memory) (i : Nat) (ps ws : List Fr) : Prop where
  keep : Stable r m n
  roots : Holds r.roots m n
  earlier : Prefix r.shifted i m n
  prior : Prefix r.denom i m n
  shifted : Stream r.shifted n i (shift y ps)
  differences : Stream r.denom n i (shift z ws)

structure Row (r : Request) (i : Nat) (m n : Arm64.Memory) (a b : Fr) : Prop where
  keep : Stable r m n
  roots : Holds r.roots m n
  earlier : Prefix r.shifted i m n
  prior : Prefix r.denom i m n
  shifted : residue n (slot r.shifted i).base = encodeValue a
  difference : residue n (slot r.denom i).base = encodeValue b

theorem Pending.start (ok : r.Valid) (c : r.eval.Canonical m) (fixed : Fixed r m n)
    (value : residue n r.y = encodeValue (r.eval.answer m)) (roots : Generated r.roots n) :
    Pending r (r.eval.atZ m) (r.eval.answer m) n 0 (r.eval.polynomial m) domain := by
  refine ⟨by rw [Nat.zero_add,r.eval.poly_length],by rw [Nat.zero_add,domain_length],
    (fixed.point.residue_eq ok.point rfl).trans c.point_eq.symm,value,
    stream_keep (stream_start c) ok.input rfl (by rw [Nat.zero_add,r.eval.poly_length]) fixed.input,?_⟩
  unfold QuotientInDomain.Stream
  rw [domain_length]
  exact values roots

theorem Pending.index (h : Pending r z y m i (p::ps) (w::ws)) : i < 4096 := by
  have len := h.count
  rw [List.length_cons] at len
  omega

theorem Pending.first (h : Pending r z y m i (p::ps) (w::ws)) (f : Stack) :
    Inputs r f i .shift m p y := ⟨h.poly.head,h.value⟩

theorem Pending.second (h : Pending r z y m i (p::ps) (w::ws)) (f : Stack)
    (ok : r.Valid) (s : Store r (slot r.shifted i) m n x) :
    Inputs r f i .den n w z := by
  have fixed := s.slotStable h.index ok ok.shifted rfl ok.shifted_inside
  have roots := s.slotHold h.index ok.shifted rfl ok.roots_inside ok.roots_space ok.roots_shifted
  exact ⟨(stream_keep h.roots ok.roots rfl h.size roots).head,
    (fixed.shared.point.residue_eq ok.point rfl).trans h.point⟩

theorem Row.of_stores (ok : r.Valid) (hi : i < 4096)
    (a : Store r (slot r.shifted i) m n x) (b : Store r (slot r.denom i) n k v) :
    Row r i m k x v := by
  have later := b.slotHold hi ok.denom rfl ok.shifted_inside ok.shifted_space ok.shifted_denom
  have prior := hold_prefix (i := i+1) later ok.shifted rfl hi
  have keep := a.slotHold hi ok.shifted rfl ok.denom_inside ok.denom_space (flip_disjoint ok.shifted_denom)
  have early := a.prior hi ok.shifted rfl ok.shifted_inside ok.shifted_space
  have history := b.prior hi ok.denom rfl ok.denom_inside ok.denom_space
  exact ⟨(a.slotStable hi ok ok.shifted rfl ok.shifted_inside).trans
      (b.slotStable hi ok ok.denom rfl ok.denom_inside),
    (a.slotHold hi ok.shifted rfl ok.roots_inside ok.roots_space ok.roots_shifted).trans
      (b.slotHold hi ok.denom rfl ok.roots_inside ok.roots_space ok.roots_denom),
    prior.cons early,fun j hj => (history j hj).trans (hold_prefix keep ok.denom rfl (Nat.le_of_lt hi) j hj),
    (prior i (by omega)).trans a.result,b.result⟩

theorem Pending.next (h : Pending r z y m i (p::ps) (w::ws)) (ok : r.Valid)
    (s : Row r i m n x v) : Pending r z y n (i+1) ps ws := by
  have a := h.count
  have b := h.size
  rw [List.length_cons] at a b
  exact ⟨by omega,by omega,(s.keep.shared.point.residue_eq ok.point rfl).trans h.point,
    (s.keep.value.residue_eq ok.value rfl).trans h.value,
    stream_keep h.poly.tail ok.input rfl (by omega) s.keep.shared.input,
    stream_keep h.roots.tail ok.roots rfl (by omega) s.roots⟩

theorem Filled.nil (r : Request) (z y : Fr) (m : Arm64.Memory) (i : Nat) :
    Filled r z y m m i [] [] :=
  ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩

theorem Filled.cons (h : Filled r z y n k (i+1) ps ws)
    (s : Row r i m n (p-y) (w-z)) : Filled r z y m k i (p::ps) (w::ws) :=
  ⟨s.keep.trans h.keep,s.roots.trans h.roots,h.earlier.cons s.earlier,h.prior.cons s.prior,
    h.shifted.finish h.earlier s.shifted,h.differences.finish h.prior s.difference⟩

#print axioms Filled.cons
#print axioms Row.of_stores
end Crypto.Kzg.ProofImpl
