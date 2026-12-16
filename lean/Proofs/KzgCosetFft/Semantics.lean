import Proofs.KzgCosetFft.Reference

set_option autoImplicit false
namespace Crypto.Kzg.CosetFft
open Crypto.Kzg.BatchInverse (words words_length words_same)
open Crypto.Kzg.QuotientInDomain (get_words)
open Crypto.Kzg.Fft (Request Canonical cells)
open Crypto.Kzg.FrInverse (encoded_canonical)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

variable {r : Request} {m u t v w : Arm64.Memory}

theorem canonical_of_words {a : Region} {n : Nat} (h : ∀ x ∈ words a t 0 n, x < FrSub.modulus) :
    Canonical a t n := by
  intro i hi
  have get := List.getElem_mem (l := words a t 0 n) (n := i) (by rw [words_length]; exact hi)
  rw [get_words a t 0 n i hi,Nat.zero_add] at get
  exact h _ get

theorem fft_canonical (h : words r.state t 0 r.n = r.answer m) : Canonical r.state t r.n := by
  apply canonical_of_words
  rw [h,Request.answer,Fft.reference]
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact encoded_canonical y

theorem data_kept (ok : r.Valid) (same : ∀ p, r.writable p → t.cells p = m.cells p) :
    words r.state t 0 r.n = words r.state m 0 r.n :=
  words_same ok.state 0 _ (by simp [Request.state])
    (fun _ _ hi p hp => same p (ok.dataSlot (by simpa using hi) p hp))

theorem roots_kept (ok : r.Valid) (same : ∀ p, r.shared p → t.cells p = m.cells p) :
    words r.roots t 0 r.n = words r.roots m 0 r.n :=
  words_same ok.roots 0 _ (by simp [Request.roots])
    (fun _ _ hi p hp => same p (ok.root (by simpa using hi) p hp))

theorem transfer_inputs (ok : r.Valid) (h : r.Inputs m) (data : Canonical r.state t r.n)
    (same : ∀ p, r.shared p → t.cells p = m.cells p) : r.Inputs t := by
  refine ⟨Eq.trans ?_ h.size,Eq.trans ?_ h.direction,data,canonical_of_words ?_⟩
  · apply read64_eq_of_cells
    intro j
    exact same _ (.inr (.inl (Crypto.ARM64.Imported.caller_region_contains_offset _ ok.length j.val j.isLt)))
  · apply read64_eq_of_cells
    intro j
    exact same _ (.inr (.inr (Crypto.ARM64.Imported.caller_region_contains_offset _ ok.mode j.val j.isLt)))
  · rw [roots_kept ok same,Fft.read_encoded h.roots.rep,Fft.encoded]
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact encoded_canonical y

theorem combine_forward (ok : r.Valid) (dir : r.inverse = false)
    (initial : ∀ p, r.writable p → u.cells p = m.cells p) (left : Shifted r u t)
    (stable : ∀ p, r.shared p → v.cells p = m.cells p)
    (between : ∀ p, r.writable p → v.cells p = t.cells p)
    (right : words r.state w 0 r.n = r.answer v) : words r.state w 0 r.n = answer r m := by
  rw [right,Request.answer,answer,roots_kept ok stable,data_kept ok between,left.output,
    data_kept ok initial,dir,forward]

theorem combine_inverse (ok : r.Valid) (dir : r.inverse = true)
    (initial : ∀ p, r.writable p → u.cells p = m.cells p)
    (stable : ∀ p, r.shared p → u.cells p = m.cells p)
    (left : words r.state t 0 r.n = r.answer u)
    (between : ∀ p, r.writable p → v.cells p = t.cells p)
    (right : Shifted r v w) : words r.state w 0 r.n = answer r m := by
  rw [right.output,data_kept ok between,left,Request.answer,answer,roots_kept ok stable,
    data_kept ok initial,dir,inverse]

end Crypto.Kzg.CosetFft
