import Proofs.KzgProofImpl.Stable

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

structure Store (r : Request) (dst : Region) (m n : Arm64.Memory) (x : Fr) : Prop where
  result : residue n dst.base = encodeValue x
  unchanged : ∀ p, r.live p → ¬r.space.Contains p → ¬dst.Contains p → n.cells p = m.cells p

variable {dst b : Region}

theorem Store.field (l : Layout r f) (run : BatchInverse.FieldCall f dst m n x) :
    Store r dst m n x := by
  refine ⟨run.result,fun p live _ away => run.unchanged p ?_ away⟩
  exact fun hp => l.apart p live (l.child p hp)

theorem Store.next (h : Store r dst m n x) (valid : dst.Valid) (width : dst.bytes = 32)
    (inside : ∀ p, dst.Contains p → r.scratch.Contains p) (stable : Still r n k) :
    Store r dst m k x :=
  ⟨((stable.hold inside).residue_eq valid width).trans h.result,
    fun p live a b => (stable p live).trans (h.unchanged p live a b)⟩

theorem Store.stable (h : Store r dst m n x) (v : r.Valid)
    (inside : ∀ p, dst.Contains p → r.scratch.Contains p) : Stable r m n := by
  refine ⟨fun p hp => h.unchanged p (.inl hp) ?_ ?_,
    fun p hp => h.unchanged p (.inr (.inr (.inr hp))) ?_ ?_⟩
  · exact fun hit => v.fixed p hp (.inl (v.space_inside p hit))
  · exact fun hit => v.fixed p hp (.inl (inside p hit))
  · exact fun hit => v.scratchValue p ⟨v.space_inside p hit,hp⟩
  · exact fun hit => v.scratchValue p ⟨inside p hit,hp⟩

theorem Store.hold (h : Store r dst m n x) (inside : ∀ p, a.Contains p → r.scratch.Contains p)
    (temp : a.Disjoint r.space) (apart : a.Disjoint dst) : Holds a m n :=
  fun p hp => h.unchanged p (.inr (.inl (inside p hp))) (fun e => temp p ⟨hp,e⟩) (fun e => apart p ⟨hp,e⟩)

theorem Store.prior (h : Store r (slot a i) m n x) (hi : i < 4096) (ok : a.Valid)
    (width : a.bytes = 131072) (inside : ∀ p, a.Contains p → r.scratch.Contains p)
    (temp : a.Disjoint r.space) : Prefix a i m n :=
  Prefix.store ok (by omega)
    (fun p hp => h.unchanged p (.inr (.inl (inside p hp))) (fun e => temp p ⟨hp,e⟩))

theorem slot_part (hi : i < 4096) (ok : a.Valid) (width : a.bytes = 131072) :
    ∀ p, (slot a i).Contains p → a.Contains p :=
  regionSlice_inside _ _ _ ok (by omega)

theorem Store.step (h : Store r (slot a i) m n x) (hi : i < 4096) (ok : a.Valid)
    (width : a.bytes = 131072) (inside : ∀ p, a.Contains p → r.scratch.Contains p)
    (latch : Still r n k) : Store r (slot a i) m k x :=
  h.next (regionSlice_valid _ _ _ ok (by omega)) rfl
    (fun p hp => inside p (slot_part hi ok width p hp)) latch

theorem Store.slotStable (h : Store r (slot a i) m n x) (hi : i < 4096) (v : r.Valid)
    (ok : a.Valid) (width : a.bytes = 131072) (inside : ∀ p, a.Contains p → r.scratch.Contains p) :
    Stable r m n := h.stable v (fun p hp => inside p (slot_part hi ok width p hp))

theorem Store.slotHold (h : Store r (slot b i) m n x) (hi : i < 4096) (ok : b.Valid)
    (width : b.bytes = 131072) (inside : ∀ p, a.Contains p → r.scratch.Contains p)
    (temp : a.Disjoint r.space) (apart : a.Disjoint b) : Holds a m n :=
  h.hold inside temp (fun p hp => apart p ⟨hp.1,slot_part hi ok width p hp.2⟩)

#print axioms Store.prior
end Crypto.Kzg.ProofImpl
