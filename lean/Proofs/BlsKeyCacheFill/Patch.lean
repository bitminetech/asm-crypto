import Proofs.BlsKeyCacheFill.Cursor
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsG1Double.Representation

namespace Crypto.BlsKeyCacheFill

open Crypto.Baseline (Address Region)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFp12Conjugate (copyWords copied_word copied_outside copiedRegion)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (caller_outside_delta)

set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

theorem copied_field (m : Arm64.Memory) (dst src : Word) (count field : Nat)
    (fits : field * 6 + 6 ≤ count) (small : 8*count < 2^64) :
    readWords (copyWords m dst src count) (dst + BitVec.ofNat 64 (48*field)) =
      readWords m (src + BitVec.ofNat 64 (48*field)) := by
  have word (i : Fin 6) :
      (copyWords m dst src count).read64 (dst + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8 * i.val)) =
        m.read64 (src + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8 * i.val)) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have address : 48*field + 8 * i.val = 8*(6*field + i.val) := by omega
    rw [address]
    exact copied_word m dst src count _ (by have := i.isLt; omega) small
  unfold readWords
  rw [show (copyWords m dst src count).read64 (dst + BitVec.ofNat 64 (48*field)) =
      m.read64 (src + BitVec.ofNat 64 (48*field)) from by simpa using word 0]
  have numeral (i : Nat) (bound : i < 6) :
      (copyWords m dst src count).read64 (dst + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8 * i)) =
        m.read64 (src + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8 * i)) := word ⟨i,bound⟩
  exact congr (congr (congr (congr (congr rfl (numeral 1 (by decide))) (numeral 2 (by decide)))
    (numeral 3 (by decide))) (numeral 4 (by decide))) (numeral 5 (by decide))

variable {r : Request} {i : Nat} {m n u : Arm64.Memory} {area : Region} {a len : Nat}

def Outside (area : Region) (m n : Arm64.Memory) : Prop :=
  ∀ p, ¬area.Contains p → n.cells p = m.cells p

theorem Outside.chain (h : Outside area m n) (k : Outside area n u) : Outside area m u :=
  fun p hp => (k p hp).trans (h p hp)

theorem Outside.slot (h : Outside (regionSlice (r.slot i) a len) m n) (v : r.Valid)
    (hi : r.active i) (fits : a + len ≤ 152) : Outside (r.slot i) m n :=
  fun p hp => h p (fun w => hp (regionSlice_inside _ _ _ (v.slot_valid hi) fits p w))

theorem Outside.field (h : Outside (regionSlice (r.slot i) a len) m n) (v : r.Valid)
    (hi : r.active i) (off : Nat) (fits : off + 48 ≤ 152) (ok : a + len ≤ 152)
    (sep : off + 48 ≤ a ∨ a + len ≤ off) :
    readWords n ((r.slot i).base + BitVec.ofNat 64 off) = readWords m ((r.slot i).base + BitVec.ofNat 64 off) := by
  apply words_of_same_cells (regionSlice (r.slot i) off 48) (regionSlice_valid _ _ _ (v.slot_valid hi) fits) le_rfl
  intro p hp
  apply h p
  intro hit
  rcases sep with b | b
  · exact regionSlices_disjoint _ _ _ _ _ (v.slot_valid hi) b ok p ⟨hp,hit⟩
  · exact regionSlices_disjoint _ _ _ _ _ (v.slot_valid hi) b fits p ⟨hit,hp⟩

theorem Outside.status (h : Outside (regionSlice (r.slot i) a len) m n) (v : r.Valid)
    (hi : r.active i) (ok : a + len ≤ 152) (sep : 8 ≤ a) :
    n.read64 (r.slot i).base = m.read64 (r.slot i).base := by
  have safe := regionSlice_valid (r.slot i) 0 8 (v.slot_valid hi) (by change 0 + 8 ≤ 152;decide)
  have z : (regionSlice (r.slot i) 0 8).base = (r.slot i).base := by simp [regionSlice]
  rw [← z]
  apply Request.word_agrees safe le_rfl
  intro p hp
  exact h p (fun hit => regionSlices_disjoint _ 0 8 a len (v.slot_valid hi) sep ok p ⟨hp,hit⟩)

def putKey (r : Request) (i : Nat) (m : Arm64.Memory) :=
  copyWords m ((r.slot i).base+8#64) (r.input i).base 6

def putPoint (r : Request) (i : Nat) (src : Address) (m : Arm64.Memory) :=
  copyWords m ((r.slot i).base+56#64) src 12

def putTag (r : Request) (i : Nat) (tag : Word) (m : Arm64.Memory) :=
  m.write64 (r.slot i).base tag

theorem putKey_outside (v : r.Valid) (hi : r.active i) :
    Outside (regionSlice (r.slot i) 8 48) m (putKey r i m) :=
  copied_outside _ _ _ 6 (regionSlice_valid _ 8 48 (v.slot_valid hi) (by change 8+48 ≤ 152;decide))

theorem putPoint_outside (v : r.Valid) (hi : r.active i) (src : Address) :
    Outside (regionSlice (r.slot i) 56 96) m (putPoint r i src m) :=
  copied_outside _ _ _ 12 (regionSlice_valid _ 56 96 (v.slot_valid hi) (by change 56+96 ≤ 152;decide))

theorem putTag_words (tag : Word) :
    putTag r i tag m = writeWords m (r.slot i).base (fun _ => tag) 1 := by
  simp [putTag,writeWords]

theorem putTag_outside (v : r.Valid) (hi : r.active i) (tag : Word) :
    Outside (regionSlice (r.slot i) 0 8) m (putTag r i tag m) := by
  intro p hp
  have valid := regionSlice_valid _ 0 8 (v.slot_valid hi) (by change 0+8 ≤ 152;decide)
  have delta := caller_outside_delta _ valid p hp
  simp [regionSlice] at delta
  rw [putTag_words]
  exact writeWords_outside _ _ _ _ _ delta

theorem entry_tag (v : r.Valid) (hi : r.active i) (tag : Word) :
    r.entryAt (putTag r i tag m) i = {r.entryAt m i with status := tag} := by
  have h := putTag_outside (m := m) v hi tag
  have z : (putTag r i tag m).read64 (r.slot i).base = tag := by
    rw [putTag_words]
    simpa using writeWords_word m (r.slot i).base (fun _ => tag) 1 0 (by decide) (by decide)
  simp only [Request.entryAt,z,h.field v hi 8 (by decide) (by decide) (by decide),
    h.field v hi 56 (by decide) (by decide) (by decide), h.field v hi 104 (by decide) (by decide) (by decide)]

theorem entry_key (v : r.Valid) (hi : r.active i) :
    r.entryAt (putKey r i m) i = {r.entryAt m i with key := r.keyAt m i} := by
  have h := putKey_outside (m := m) v hi
  have z : readWords (putKey r i m) ((r.slot i).base+8#64) = readWords m (r.input i).base := by
    simpa [putKey] using copied_field m ((r.slot i).base+8#64) (r.input i).base 6 0 (by decide) (by decide)
  simp only [Request.entryAt,Request.keyAt,z,h.status v hi (by decide) (by decide),
    h.field v hi 56 (by decide) (by decide) (by decide),h.field v hi 104 (by decide) (by decide) (by decide)]

theorem entry_point (v : r.Valid) (hi : r.active i) (src : Address) :
    r.entryAt (putPoint r i src m) i =
      {r.entryAt m i with x := (readPoint m src).x, y := (readPoint m src).y} := by
  have h := putPoint_outside (m := m) v hi src
  have x : readWords (putPoint r i src m) ((r.slot i).base+56#64) = readWords m src := by
    simpa [putPoint] using copied_field m ((r.slot i).base+56#64) src 12 0 (by decide) (by decide)
  have y : readWords (putPoint r i src m) ((r.slot i).base+104#64) = readWords m (src+48#64) := by
    simpa [putPoint,BitVec.add_assoc] using copied_field m ((r.slot i).base+56#64) src 12 1 (by decide) (by decide)
  simp only [Request.entryAt,readPoint,x,y,h.status v hi (by decide) (by decide),
    h.field v hi 8 (by decide) (by decide) (by decide)]

end Crypto.BlsKeyCacheFill
