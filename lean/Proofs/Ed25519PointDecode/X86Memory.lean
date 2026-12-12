import Proofs.Ed25519PointDecode.X86Sign
import Proofs.Ed25519PointDecode.X86EntryReplay

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (read64_write64)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.X25519.Add (fieldRegion Words ofLE_words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Ed25519.PointAdd.X86_64 (memoryWordsAgrees)
open EthLib.Base.ByteOrder (ofLE)
open PointEncode (Encoding)

theorem writeWord_frame (m : Mem) (value : Val) {r : Region} (fits : r.Valid)
    (off : Nat) (inside : off + 8 ≤ r.bytes) {p : Val} (outside : ¬r.Contains p) :
    (m.writeSize .q (r.base + BitVec.ofNat 64 off) value).read p = m.read p := by
  have valid := slice_valid fits inside (by decide : 0 < 8)
  apply store64_outside
  exact caller_outside_delta _ valid p
    (fun there => outside (slice_inside fits inside (by decide : 0 < 8) _ there))

theorem writeWords_frame (m : Mem) (region : Region) (values : Nat → Val) (n : Nat)
    (fits : region.Valid) (within : 8 * n ≤ region.bytes) (p : Val) (outside : ¬region.Contains p) :
    (writeWords m region.base values n).read p = m.read p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold writeWords
    exact (writeWord_frame _ _ fits (8 * n) (by omega) outside).trans (ih (by omega))

theorem readWord_frame {m t : Mem} {r : Region} (fit : r.Valid) (off : Nat) (within : off + 8 ≤ r.bytes)
    (same : ∀ p, r.Contains p → t.read p = m.read p) :
    t.readSize .q (r.base + BitVec.ofNat 64 off) = m.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr
  intro j small
  change j < 8 at small
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply same
  exact caller_region_contains_offset _ fit (off + j) (by omega)

theorem writeWords_word (m : Mem) (r : Region) (values : Nat → Val) (n : Nat) (fits : r.Valid)
    (within : 8 * n ≤ r.bytes) (i : Nat) (atWord : i < n) :
    (writeWords m r.base values n).readSize .q (r.base + BitVec.ofNat 64 (8 * i)) = values i := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold writeWords
    by_cases last : i = n
    · subst i
      exact read64_write64 _ _ _
    · have earlier : i < n := by omega
      refine Eq.trans ?_ (ih (by omega) earlier)
      apply Mem.readN_congr
      intro j small
      change j < 8 at small
      apply store64_outside
      have l : (slice r (8 * i) 8).Valid := slice_valid fits (by omega) (by decide)
      have h : (slice r (8 * n) 8).Valid := slice_valid fits (by omega) (by decide)
      exact caller_outside_delta _ h _ (fun hit =>
        disjointSlices fits (by omega : 8 * i + 8 ≤ r.bytes) (by omega : 8 * n + 8 ≤ r.bytes)
          (by decide) (by decide) (by omega : 8 * i + 8 ≤ 8 * n) _
          ⟨caller_region_contains_offset _ l j small, hit⟩)

attribute [local irreducible] writeWords Mem.readSize in
set_option maxHeartbeats 1000000 in
theorem writeWords_field (m : Mem) (r : Region) (values : Nat → Val) (fits : r.Valid)
    (count : r.bytes = 32) (s : Cpu) :
    memoryWords {s with mem := writeWords m r.base values 4} r.base =
      ⟨values 0, values 1, values 2, values 3⟩ := by
  have h0 := writeWords_word m r values 4 fits (by omega) 0 (by decide)
  have h1 := writeWords_word m r values 4 fits (by omega) 1 (by decide)
  have h2 := writeWords_word m r values 4 fits (by omega) 2 (by decide)
  have h3 := writeWords_word m r values 4 fits (by omega) 3 (by decide)
  let t := writeWords m r.base values 4
  change Words.mk (t.readSize .q r.base) (t.readSize .q (r.base + 8#64))
    (t.readSize .q (r.base + 16#64)) (t.readSize .q (r.base + 24#64)) = _
  have w0 : t.readSize .q r.base = values 0 := by simpa only [BitVec.ofNat_eq_ofNat, Nat.mul_zero, BitVec.add_zero] using h0
  have w1 : t.readSize .q (r.base + 8#64) = values 1 := by simpa only [Nat.reduceMul, BitVec.ofNat_eq_ofNat] using h1
  have w2 : t.readSize .q (r.base + 16#64) = values 2 := by simpa only [Nat.reduceMul, BitVec.ofNat_eq_ofNat] using h2
  have w3 : t.readSize .q (r.base + 24#64) = values 3 := by simpa only [Nat.reduceMul, BitVec.ofNat_eq_ofNat] using h3
  rw [w0, w1, w2, w3]

end Crypto.Ed25519.PointDecode.X86_64
