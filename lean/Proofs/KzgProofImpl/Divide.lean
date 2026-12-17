import Proofs.KzgProofImpl.Fill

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

open Crypto.Kzg.BatchInverse (zero_test)
open Crypto.Kzg.FrSub (modulus)

structure Entries (r : Request) (z y : Fr) (poly : List Fr) (m : Arm64.Memory) (i : Nat)
    (ws xs vs : List Fr) : Prop where
  count : i + ws.length = 4096
  shifted : i + xs.length = 4096
  inv : i + vs.length = 4096
  yval : residue m r.y = encodeValue y
  data : r.eval.inputs m = poly.map encodeValue
  roots : Stream r.roots m i ws
  differences : Stream r.denom m i (shift z ws)
  factors : Stream r.shifted m i xs
  reciprocals : Stream r.inverses m i vs

def terms (z y : Fr) (poly ws xs vs : List Fr) :=
  (ws.zip (xs.zip vs)).map (choose z y poly)

structure Divided (r : Request) (z y : Fr) (poly : List Fr) (m n : Arm64.Memory) (i : Nat)
    (ws xs vs : List Fr) : Prop where
  keep : Stable r m n
  prior : Prefix r.quotient i m n
  output : Stream r.quotient n i (terms z y poly ws xs vs)

variable {poly : List Fr}

theorem Entries.index (h : Entries r z y poly m i (w::ws) (x::xs) (v::vs)) :
    i < 4096 := by
  have e := h.count
  rw [List.length_cons] at e
  omega

theorem Entries.test (h : Entries r z y poly m i (w::ws) (x::xs) (v::vs)) :
    residue m (slot r.denom i).base = 0 ↔ (w-z).isZero = true := by
  have eq : residue m (slot r.denom i).base = encodeValue (w-z) :=
    (show Stream r.denom m i ((w-z)::shift z ws) from h.differences).head
  rw [eq,zero_test]

theorem Entries.scale (h : Entries r z y poly m i (w::ws) (x::xs) (v::vs)) (f : Stack) :
    Inputs r f i .scale m x v := ⟨h.factors.head,h.reciprocals.head⟩

theorem Entries.hit (h : Entries r z y poly m i (w::ws) (x::xs) (v::vs)) :
    (r.hit i).Canonical m ∧ (r.hit i).answer m =
      encodeValue (computeQuotientEvalWithinDomain w poly.toArray y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact h.roots.head.symm ▸ encoded_canonical w
  · exact h.yval.symm ▸ encoded_canonical y
  · change ∀ a ∈ r.eval.inputs m, a < modulus
    rw [h.data]
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact encoded_canonical u
  · change QuotientInDomain.reference (residue m (slot r.roots i).base)
      (r.eval.inputs m) (residue m r.y) = _
    rw [h.roots.head,h.data,h.yval]
    simp [QuotientInDomain.reference,decode_encodeValue,List.map_map,Function.comp_def]

theorem Entries.still (h : Entries r z y poly m i ws xs vs) (ok : r.Valid) (s : Still r m n) :
    Entries r z y poly n i ws xs vs := by
  have size : i + (shift z ws).length = 4096 := by rw [shift,List.length_map,h.count]
  exact ⟨h.count,h.shifted,h.inv,(s.stable.value.residue_eq ok.value rfl).trans h.yval,
    (s.stable.shared.inputs ok).trans h.data,
    stream_keep h.roots ok.roots rfl h.count (s.hold ok.roots_inside),
    stream_keep h.differences ok.denom rfl size (s.hold ok.denom_inside),
    stream_keep h.factors ok.shifted rfl h.shifted (s.hold ok.shifted_inside),
    stream_keep h.reciprocals ok.inverses rfl h.inv (s.hold ok.inverses_inside)⟩

theorem Entries.next {q : Fr} (h : Entries r z y poly m i (w::ws) (x::xs) (v::vs))
    (ok : r.Valid) (s : Store r (slot r.quotient i) m n q) :
    Entries r z y poly n (i+1) ws xs vs := by
  have a := h.count
  have b := h.shifted
  have c := h.inv
  rw [List.length_cons] at a b c
  have keep := s.slotStable h.index ok ok.quotient rfl ok.quotient_inside
  have delta : Stream r.denom m (i+1) (shift z ws) :=
    (show Stream r.denom m i ((w-z)::shift z ws) from h.differences).tail
  exact ⟨by omega,by omega,by omega,(keep.value.residue_eq ok.value rfl).trans h.yval,
    (keep.shared.inputs ok).trans h.data,
    stream_keep h.roots.tail ok.roots rfl (by omega)
      (s.slotHold h.index ok.quotient rfl ok.roots_inside ok.roots_space ok.roots_quotient),
    stream_keep delta ok.denom rfl (by rw [shift,List.length_map];omega)
      (s.slotHold h.index ok.quotient rfl ok.denom_inside ok.denom_space ok.denom_quotient),
    stream_keep h.factors.tail ok.shifted rfl (by omega)
      (s.slotHold h.index ok.quotient rfl ok.shifted_inside ok.shifted_space ok.shifted_quotient),
    stream_keep h.reciprocals.tail ok.inverses rfl (by omega)
      (s.slotHold h.index ok.quotient rfl ok.inverses_inside ok.inverses_space ok.inverses_quotient)⟩

theorem Divided.nil (r : Request) (z y : Fr) (poly : List Fr) (m : Arm64.Memory) (i : Nat) :
    Divided r z y poly m m i [] [] [] :=
  ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl,rfl⟩

theorem Divided.cons (h : Divided r z y poly n k (i+1) ws xs vs)
    (s : Store r (slot r.quotient i) m n (choose z y poly (w,x,v)))
    (ok : r.Valid) (hi : i < 4096) : Divided r z y poly m k i (w::ws) (x::xs) (v::vs) :=
  ⟨(s.slotStable hi ok ok.quotient rfl ok.quotient_inside).trans h.keep,
    h.prior.cons (s.prior hi ok.quotient rfl ok.quotient_inside ok.quotient_space),
    h.output.finish h.prior s.result⟩

#print axioms Entries.hit
#print axioms Entries.next
#print axioms Divided.cons
end Crypto.Kzg.ProofImpl
