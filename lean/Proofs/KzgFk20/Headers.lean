import Proofs.KzgFk20.Frame

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace Crypto.Kzg.Fk20
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Scratch slot residue words words_same)
open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {r : Request} {f g : Stack} {m n k u : Arm64.Memory} {p : Address} {i : Nat}

def mark (r : Request) (e : Nat) (m : Arm64.Memory) := (m.write64 r.length.base (BitVec.ofNat 64 (width e))).write64 (r.arena e).base (BitVec.ofNat 64 (G1Lincomb.required (width e)))

theorem read_written (m : Arm64.Memory) (p w : Address) : (m.write64 p w).read64 p = w := by
  simpa only [writeWords,Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
    writeWords_word m p (fun _ => w) 1 0 (by decide) (by decide)

theorem mark_arena {e : Nat} (ok : r.Valid) (m : Arm64.Memory) (off : ¬(r.arena e).Contains p) :
    (mark r e m).cells p = (m.write64 r.length.base (BitVec.ofNat 64 (width e))).cells p := by
  refine write64_cells_outside _ _ _ _ ?_
  exact Nat.le_trans (by change 8 ≤ G1Lincomb.required (width e); unfold G1Lincomb.required;omega) (caller_outside_delta _ (ok.arena e) p off)

theorem mark_count (e : Nat) (ok : r.Valid) (m : Arm64.Memory) :
    (mark r e m).read64 r.length.base = (BitVec.ofNat 64 (width e)) := by
  refine Eq.trans ?_ (read_written m r.length.base (BitVec.ofNat 64 (width e)))
  apply read64_eq_of_cells
  intro j
  exact mark_arena ok m (fun hit => ok.length_arena e _ ⟨caller_region_contains_offset _ ok.length _ j.isLt,hit⟩)

theorem mark_frame (e : Nat) (ok : r.Valid) (m : Arm64.Memory) :
    ReturnFrame r f m (mark r e m) (fun q => r.length.Contains q ∨ (r.arena e).Contains q) :=
  ⟨fun q _ off => (mark_arena ok m (fun h => off (.inr h))).trans
    (write64_cells_outside _ _ _ _ (caller_outside_delta _ ok.length q (fun h => off (.inl h))))⟩


variable {e : Nat} {st : TrustedSetup}

def headers (r : Request) (e : Nat) (p : Address) :=
  r.length.Contains p ∨ (r.arena e).Contains p

theorem Layout.headers (l : Layout r f) (e : Nat) (p : Address) (h : Fk20.headers r e p) :
    r.scratch.Contains p := h.elim (l.valid.length_inside p) (l.valid.arena_inside e p)

theorem Layout.marked (l : Layout r f) (e : Nat)
    (stable : BatchInverse.Outside f.callee (mark r e n) k) :
    ReturnFrame r f n k (Fk20.headers r e) :=
  ⟨fun q hf hd => (stable q hf).trans ((mark_frame e (f := f) l.valid n).outside q hf hd)⟩

theorem marked (l : Layout r f) (h : r.Inputs st n) (he : e < 63)
    (stable : BatchInverse.Outside f.callee (mark r e n) k) :
    (r.combination e).Inputs k := by
  have keep := l.marked e stable
  have ready := (keep.shared l (fun q a => .inl (l.headers e q a))).inputs l.valid h
  have scratch (p : Address) (hp : r.scratch.Contains p) :
      k.cells p = (mark r e n).cells p :=
    stable p (mt (l.child p) (l.apart p (.inr (.inl hp))))
  refine ready.linear he (Eq.trans ?_ (mark_count e l.valid n))
    (Eq.trans ?_ (read_written (n.write64 r.length.base (BitVec.ofNat 64 (width e)))
      (r.arena e).base (BitVec.ofNat 64 (G1Lincomb.required (width e)))))
  · apply read64_eq_of_cells
    exact fun j => scratch _ (l.valid.length_inside _ (caller_region_contains_offset _ l.valid.length _ j.isLt))
  · apply read64_eq_of_cells
    intro j
    exact scratch _ (l.valid.arena_inside e _ (caller_region_contains_offset _ (l.valid.arena e) j.val
      (by change j.val < G1Lincomb.required (width e); unfold G1Lincomb.required;have := j.isLt;omega)))

#print axioms marked
end Crypto.Kzg.Fk20
