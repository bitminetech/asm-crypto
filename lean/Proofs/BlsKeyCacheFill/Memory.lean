import Proofs.BlsKeyCacheFill.Request

set_option maxHeartbeats 3000000
namespace Crypto.BlsKeyCacheFill.Request

open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
variable {r : Request} {m n : Arm64.Memory}

theorem word_agrees {area : Region} (valid : area.Valid) (fit : 8 ≤ area.bytes)
    (same : ∀ p, area.Contains p → m.cells p = n.cells p) : m.read64 area.base = n.read64 area.base := by
  apply read64_eq_of_cells
  intro i
  exact same _ (caller_region_contains_offset _ valid _ (lt_of_lt_of_le i.isLt fit))

theorem Valid.read_eq (v : r.Valid) (same : ∀ p, r.fixed p → m.cells p = n.cells p) :
    read m r.args = read n r.args := by
  have f : m.read64 r.args.firstPtr = n.read64 r.args.firstPtr :=
    word_agrees (m := m) (n := n) (area := r.firstWord) v.firstValid le_rfl (fun p hit => same p (.inl hit))
  have c : m.read64 r.args.countPtr = n.read64 r.args.countPtr :=
    word_agrees (m := m) (n := n) (area := r.countWord) v.countValid le_rfl (fun p hit => same p (.inr (.inl hit)))
  have q (i : Nat) (fit : i+8 ≤ 32) :
      m.read64 (r.args.cache + BitVec.ofNat 64 i) = n.read64 (r.args.cache + BitVec.ofNat 64 i) :=
    word_agrees (m := m) (n := n) (area := regionSlice r.header i 8) (regionSlice_valid r.header i 8 v.header_valid fit) le_rfl
      (fun p hit => same p (.inr (.inr (regionSlice_inside _ _ _ v.header_valid fit p hit))))
  have z := q 0 (by decide)
  simp only [BitVec.add_zero] at z
  rw [read,read,f,c,z,q 8 (by decide),q 16 (by decide),q 24 (by decide)]

theorem Valid.entry_eq (v : r.Valid) {i : Nat} (hi : r.active i)
    (same : ∀ p, (r.slot i).Contains p → m.cells p = n.cells p) :
    r.entryAt m i = r.entryAt n i := by
  have good := v.slot_valid hi
  have q (off : Nat) (fit : off + 48 ≤ 152) :
      readWords m ((r.slot i).base + BitVec.ofNat 64 off) =
      readWords n ((r.slot i).base + BitVec.ofNat 64 off) :=
    words_of_same_cells (regionSlice (r.slot i) off 48) (regionSlice_valid _ _ _ good fit)
      le_rfl (fun p hit => same p (regionSlice_inside _ _ _ good fit p hit))
  unfold entryAt
  dsimp only
  rw [word_agrees good (by change 8 ≤ 152; decide) same,q 8 (by decide),q 56 (by decide),q 104 (by decide)]

theorem Valid.exclusive (v : r.Valid) (p : Address) (out : r.writable p) (input : r.readable p) : False := by
  obtain ⟨i,hi,here⟩ := out
  have inside := v.slot_inside hi p here
  rcases input with (a | b | c) | ⟨j,hj,key⟩
  · exact v.firstApart p ⟨a,inside⟩
  · exact v.countApart p ⟨b,inside⟩
  · exact v.header_apart hi p ⟨c,here⟩
  · exact v.keysApart j hj p ⟨key,inside⟩

end Crypto.BlsKeyCacheFill.Request
