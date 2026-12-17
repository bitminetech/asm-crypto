import Proofs.KzgG1Fft.Site

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Crypto.Kzg.G1Fft
open Crypto.Baseline (Region)
open Crypto.Kzg.BatchInverse (Stack Outside flip_disjoint)
open Crypto.BlsG1Double (readPoint decode)
open Crypto.BlsG1Neg (copiedMemory copied_words_memory copyRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

variable {r : Request} {f : Stack} {c : Cursor} {m n t u w z : Arm64.Memory}
    {i : Nat} {a b : Region} {v : Sample}

structure Copied (a b : Region) (m t : Arm64.Memory) : Prop where
  frame : Outside b m t
  value : readPoint t b.base = readPoint m a.base

theorem copied (m : Arm64.Memory) (va : a.Valid) (vb : b.Valid)
    (wa : a.bytes = 144) (wb : b.bytes = 144) (sep : a.Disjoint b) :
    Copied a b m (copiedMemory 18 m a.base b.base) := by
  have src : copyRegion a.base 18 = a := by cases a;simpa [copyRegion] using wa.symm
  have dst : copyRegion b.base 18 = b := by cases b;simpa [copyRegion] using wb.symm
  rw [copied_words_memory _ _ _ _ (by rwa [src]) (by rwa [dst]) (by rwa [src,dst])]
  constructor
  · intro p hp
    have delta := caller_outside_delta b vb p hp
    exact writeWords_outside _ _ _ 18 p (by omega)
  · apply point_of_words
    intro j hj
    exact writeWords_word _ _ _ 18 j hj (by decide)

theorem state_same (l : Layout r f) (h : Outside f.area m t) (hi : i < r.n) :
    readPoint t (pointSlot r.state i).base = readPoint m (pointSlot r.state i).base :=
  same_point (l.data hi).valid rfl (fun p hp =>
    h p (l.apart p (.inr (l.valid.dataSlot hi p hp))))

theorem canonical_move (l : Layout r f) (h : Outside f.area m t)
    (v : Canonical r.state m r.n) : Canonical r.state t r.n := by
  intro i hi
  rw [state_same l h hi]
  exact v i hi

theorem high_ready (l : Layout r f) (hc : c.Valid r.k)
    (hi : HasPoint m (hiSlot r c) v.hi) (h : Applied r f c .canonical m t v) :
    Inputs r f c t v .mul :=
  ⟨hi.move (state_same l (h.frame.localOnly l (l.inside 288 32 (by decide))) hc.hi),h.result⟩

theorem low_ready (l : Layout r f) (hc : c.Valid r.k)
    (lo : HasPoint m (loSlot r c) v.lo)
    (a₀ : Applied r f c .canonical m n v) (a₁ : Applied r f c .mul n t v)
    (a₂ : Applied r f c .neg t u v) : Inputs r f c u v .diff := by
  have keep := (a₀.frame.localOnly l (l.inside 288 32 (by decide))).trans
    ((a₁.frame.localOnly l (l.inside 0 144 (by decide))).trans
      (a₂.frame.localOnly l (l.inside 144 144 (by decide))))
  exact ⟨lo.move (state_same l keep hc.lo),a₂.result⟩

theorem sum_ready (l : Layout r f) (hc : c.Valid r.k)
    (a₁ : Applied r f c .mul n t v) (a₂ : Applied r f c .neg t u v)
    (ready : Inputs r f c u v .diff) (a₃ : Applied r f c .diff u w v) :
    Inputs r f c w v .sum := by
  have args := l.blocks hc .diff
  have previous := l.blocks hc .neg
  have h : HasPoint t (mulSlot f) v.term := a₁.result
  change HasPoint _ _ _ ∧ HasPoint _ _ _ at ready
  exact ⟨ready.1.move (a₃.frame.other args.x args.first),
    h.move ((a₃.frame.other l.temp.toBlock (flip_disjoint (l.away 0 144 (by decide) hc.hi))).trans
      (a₂.frame.other previous.x previous.first))⟩

end Crypto.Kzg.G1Fft
