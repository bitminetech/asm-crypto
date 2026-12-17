import Proofs.KzgProofImpl.Batch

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

theorem values_array (r : Region) (m : Arm64.Memory) (n : Nat) :
    ((words r m 0 n).map decodeValue).toArray = (Fft.values r m n).toArray := by
  apply Array.ext
  · simp only [List.size_toArray,List.length_map,BatchInverse.words_length,Vector.size_toArray]
  · intro i hi hj
    have lt : i < n := by simpa only [Vector.size_toArray] using hj
    simp only [List.getElem_toArray,List.getElem_map,QuotientInDomain.get_words _ _ _ _ _ lt,
      Nat.zero_add,Fft.values,Vector.getElem_toArray,Vector.getElem_ofFn,Fft.cells]

structure ReadyLinear (r : Request) (st : TrustedSetup) (m n : Arm64.Memory) : Prop where
  setup : r.Setup st n
  value : residue n r.y = encodeValue (r.eval.answer m)
  scalars : Stream r.quotient n 0 (r.scalars m)

theorem ReadyLinear.canonical (h : ReadyLinear r st m n) : Fft.Canonical r.quotient n 4096 := by
  have eq := h.scalars
  unfold QuotientInDomain.Stream at eq
  rw [r.scalars_width] at eq
  intro i hi
  have mem : Fft.cells r.quotient n i ∈ (r.scalars m).map encodeValue := by
    rw [← eq]
    have hit := List.getElem_mem (l := words r.quotient n 0 4096) (n := i)
      (by rw [BatchInverse.words_length]; exact hi)
    rw [QuotientInDomain.get_words _ _ _ _ _ hi,Nat.zero_add] at hit
    exact hit
  obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
  rw [← eq]
  exact encoded_canonical x

theorem stream_exact (eq : Stream a n 0 xs) (len : xs.length = 4096) :
    (Fft.values a n 4096).toArray = xs.toArray := by
  unfold QuotientInDomain.Stream at eq
  rw [len] at eq
  rw [← values_array,eq]
  simp [List.map_map,Function.comp_def,decode_encodeValue]

theorem ReadyLinear.exact (h : ReadyLinear r st m n) :
    (r.combination.xs n).toArray = (r.scalars m).toArray :=
  stream_exact h.scalars (r.scalars_width m)

theorem ReadyLinear.inputs (h : ReadyLinear r st m n) (count : n.read64 r.length.base = 4096#64)
    (size : n.read64 r.arena.base = 168232#64) : r.combination.Inputs n :=
  ⟨count,size,h.setup.data,h.setup.curve,h.canonical⟩

theorem ReadyLinear.move (h : ReadyLinear r st m n) (ok : r.Valid)
    (keep : Stable r n k) (same : Holds r.quotient n k) : ReadyLinear r st m k :=
  ⟨keep.shared.setup ok h.setup,(keep.value.residue_eq ok.value rfl).trans h.value,
    stream_keep h.scalars ok.quotient rfl (by rw [Nat.zero_add,r.scalars_width]) same⟩

theorem ReadyLinear.finish {code : BitVec 64} (h : ReadyLinear r st m n) (ok : r.Valid)
    (run : r.combination.Result n k code) (same : Holds r.value n k) : r.Result st m k :=
  Request.finish h.setup h.exact ((same.residue_eq ok.value rfl).trans h.value) run

variable {first last : Arm64.Memory} {count : Address}

theorem prepared (ok : r.Valid) (setup : r.Setup st m) (fixed : Fixed r m first)
    (value : residue first r.y = encodeValue (r.eval.answer m))
    (fill : Filled r (r.eval.atZ m) (r.eval.answer m) first n 0 (r.eval.polynomial m) domain)
    (inv : Inverted r count n k) (latch : Still r k u)
    (done : Divided r (r.eval.atZ m) (r.eval.answer m) (r.eval.polynomial m) u last 0
      domain (shift (r.eval.answer m) (r.eval.polynomial m)) (reciprocals (r.eval.atZ m) domain)) :
    ReadyLinear r st m last := by
  have stable := ((fill.keep.trans (inv.keep ok)).trans latch.stable).trans done.keep
  exact ⟨(fixed.trans stable.shared).setup ok setup,
    (stable.value.residue_eq ok.value rfl).trans value,done.output⟩

#print axioms ReadyLinear.exact
#print axioms ReadyLinear.finish
#print axioms prepared
end Crypto.Kzg.ProofImpl
