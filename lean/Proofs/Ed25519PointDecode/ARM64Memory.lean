import Proofs.Ed25519PointDecode.ARM64Sign

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open PointEncode (Encoding)
open Crypto.ARM64.Imported (address_reconstruct address_delta runDecoded)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (heldField slice_inside disjointSlices slice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.X25519.Add (Words fieldRegion ofLE_words B)
open Crypto.X25519.Add.ARM64 (readWords)
open EthLib.Base.ByteOrder (ofLE toLE)

theorem outsideDelta {a : Region} (valid : a.Valid) {p : BitVec 64} (outside : ¬a.Contains p) :
    a.bytes ≤ (p - a.base).toNat := by
  by_contra! close
  have hit := regionMember a valid _ close
  have offset : a.base + BitVec.ofNat 64 (p - a.base).toNat = p := by
    exact address_reconstruct _ _
  exact outside (offset ▸ hit)

theorem writeFieldFrame (m : Arm64.Memory) (base : BitVec 64) (words : Nat → BitVec 64)
    (valid : (fieldRegion base).Valid) (p : BitVec 64) (outside : ¬(fieldRegion base).Contains p) :
    (writeWords m base words 4).cells p = m.cells p :=
  writeWords_outside _ _ _ _ _ (outsideDelta valid outside)

theorem readWrittenWords (m : Arm64.Memory) (base : BitVec 64) (words : Nat → BitVec 64) :
    readWords (writeWords m base words 4) base = ⟨words 0, words 1, words 2, words 3⟩ := by
  have w0 := writeWords_word m base words 4 0 (by decide) (by decide)
  have w1 := writeWords_word m base words 4 1 (by decide) (by decide)
  have w2 := writeWords_word m base words 4 2 (by decide) (by decide)
  have w3 := writeWords_word m base words 4 3 (by decide) (by decide)
  simp only [readWords, Words.mk.injEq]
  exact ⟨by simpa using w0, w1, w2, w3⟩

theorem heldReadWords {m n : Arm64.Memory} {a : Region} (valid : a.Valid) (width : a.bytes = 32)
    (same : ∀ p, a.Contains p → m.cells p = n.cells p) :
    (readWords m a.base).bytes = (readWords n a.base).bytes := by
  have word (off : Nat) (fit : off + 8 ≤ 32) :
      m.read64 (a.base + BitVec.ofNat 64 off) = n.read64 (a.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro byte
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (regionMember a valid _ (by rw [width]; have := byte.isLt; omega))
  apply congrArg Words.bytes
  exact Words.mk.injEq .. |>.mpr ⟨by simpa using word 0 (by decide), word 8 (by decide),
    word 16 (by decide), word 24 (by decide)⟩

theorem writtenThenHeld {m : Arm64.Memory} {a b : BitVec 64} {words : Nat → BitVec 64}
    (left : (fieldRegion a).Valid) (right : (fieldRegion b).Valid)
    (apart : (fieldRegion a).Disjoint (fieldRegion b)) :
    (readWords (writeWords m a words 4) b).bytes = (readWords m b).bytes := by
  exact heldReadWords (a := fieldRegion b) right rfl (fun p hit => writeFieldFrame m a words left p (fun store => apart p ⟨store, hit⟩))

set_option maxHeartbeats 2000000 in
theorem initializedConstants_bytes {s : State} (g : PrefixPlacement base s) :
    (readWords (initializedMemory s) (s.sp + 288#64)).bytes = PointDecode.zero ∧
    (readWords (initializedMemory s) (s.sp + 320#64)).bytes = PointDecode.one := by
  have z := (g.localRegion 288 (by decide) (by decide)).1
  have o := (g.localRegion 320 (by decide) (by decide)).1
  have apart : (fieldRegion (s.sp + 320#64)).Disjoint (fieldRegion (s.sp + 288#64)) :=
    g.localsDisjoint 320 288 (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold initializedMemory
  constructor
  · rw [writtenThenHeld o z apart, readWrittenWords]
    decide +kernel
  · rw [readWrittenWords]
    decide +kernel

theorem initializedMemory_frame {base : BitVec 64} {s : State} (g : PrefixPlacement base s)
    (p : BitVec 64) (outZero : ¬(localField s 288).Contains p) (outOne : ¬(localField s 320).Contains p) :
    (initializedMemory s).cells p = s.mem.cells p :=
  (writeFieldFrame _ _ _ (g.localRegion 320 (by decide) (by decide)).1 p outOne).trans
    (writeFieldFrame _ _ _ (g.localRegion 288 (by decide) (by decide)).1 p outZero)

theorem copyCoordinate_bytes (m : Arm64.Memory) (source destination : BitVec 64) :
    (readWords (copyMemory m source destination) destination).bytes = (readWords m source).bytes := by
  unfold copyMemory
  rw [readWrittenWords]
  apply congrArg Words.bytes
  exact Words.mk.injEq .. |>.mpr ⟨by simp [wordsAt, readWords], rfl, rfl, rfl⟩

end Crypto.Ed25519.PointDecode.ARM64
