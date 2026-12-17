import Proofs.KzgProofImpl.Divide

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

variable {count : Address}

theorem batch_read (r : Request) (n : m.read64 count = 4096#64) :
    BatchInverse.Request.read m (r.batch count).args = r.batch count := by
  simp only [Request.batch,BatchInverse.Request.read,n]
  rfl

theorem Filled.inputs (h : Filled r z y m n 0 ps ws) (len : ws.length = 4096)
    (count : Address) : (r.batch count).inputs n = (shift z ws).map encodeValue := by
  have eq := h.differences
  unfold QuotientInDomain.Stream at eq
  rw [show (shift z ws).length = 4096 by rw [shift,List.length_map,len]] at eq
  exact eq

theorem Filled.canonical (h : Filled r z y m n 0 ps ws) (len : ws.length = 4096)
    (count : Address) : (r.batch count).Canonical n := by
  intro a ha
  rw [h.inputs len] at ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact encoded_canonical b

theorem reciprocal_length (z : Fr) (ws : List Fr) : (reciprocals z ws).length = ws.length := by
  rw [reciprocals,BatchInverse.suffix_length,shift,List.length_map]

structure Inverted (r : Request) (count : Address) (m n : Arm64.Memory) : Prop where
  output : (r.batch count).outputs n = BatchInverse.reference ((r.batch count).inputs m)
  fixed : ∀ p, r.live p → ¬r.inverses.Contains p → n.cells p = m.cells p

theorem Inverted.keep (h : Inverted r count m n) (ok : r.Valid) : Stable r m n :=
  ⟨fun p hp => h.fixed p (.inl hp) (fun x => ok.fixed p hp (.inl (ok.inverses_inside p x))),
    fun p hp => h.fixed p (.inr (.inr (.inr hp)))
      (fun x => ok.scratchValue p ⟨ok.inverses_inside p x,hp⟩)⟩

theorem Inverted.hold (h : Inverted r count m n) (inside : ∀ p, a.Contains p → r.scratch.Contains p)
    (apart : a.Disjoint r.inverses) : Holds a m n :=
  fun p hp => h.fixed p (.inr (.inl (inside p hp))) (fun x => apart p ⟨hp,x⟩)

theorem Inverted.entries (inv : Inverted r count n k) (ok : r.Valid)
    (h : Filled r z y m n 0 ps ws) (ll : ps.length = 4096) (len : ws.length = 4096)
    (data : r.eval.inputs m = ps.map encodeValue) (value : residue m r.y = encodeValue y)
    (roots : Stream r.roots m 0 ws) :
    Entries r z y ps k 0 ws (shift y ps) (reciprocals z ws) := by
  have keep := h.keep.trans (inv.keep ok)
  have shifted : 0 + (shift y ps).length = 4096 := by rw [Nat.zero_add,shift,List.length_map,ll]
  have den : 0 + (shift z ws).length = 4096 := by rw [Nat.zero_add,shift,List.length_map,len]
  refine ⟨by omega,shifted,by rw [Nat.zero_add,reciprocal_length,len],
    (keep.value.residue_eq ok.value rfl).trans value,(keep.shared.inputs ok).trans data,
    stream_keep roots ok.roots rfl (by omega)
      (h.roots.trans (inv.hold ok.roots_inside ok.roots_inverses)),
    stream_keep h.differences ok.denom rfl den (inv.hold ok.denom_inside ok.denom_inverses),
    stream_keep h.shifted ok.shifted rfl shifted (inv.hold ok.shifted_inside ok.shifted_inverses),?_⟩
  have out := inv.output
  rw [h.inputs len,batch] at out
  unfold QuotientInDomain.Stream
  rw [reciprocal_length,len]
  exact out

theorem Pending.entries (start : Pending r z y m 0 ps ws)
    (h : Filled r z y m n 0 ps ws) (inv : Inverted r count n k) (ok : r.Valid) :
    Entries r z y ps k 0 ws (shift y ps) (reciprocals z ws) := by
  have ll : ps.length = 4096 := by simpa only [Nat.zero_add] using start.count
  have len : ws.length = 4096 := by simpa only [Nat.zero_add] using start.size
  have eq := start.poly
  unfold QuotientInDomain.Stream at eq
  rw [ll] at eq
  exact inv.entries ok h ll len eq start.value start.roots

#print axioms Pending.entries
end Crypto.Kzg.ProofImpl
