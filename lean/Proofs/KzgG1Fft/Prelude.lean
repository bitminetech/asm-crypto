import Proofs.KzgG1Fft.Protect

set_option autoImplicit false
namespace Crypto.Kzg.G1Fft
open Crypto.Baseline (Region)
open Crypto.Kzg.BatchInverse (Stack Outside load_same)
open Crypto.KzgBitReversal (entries arena address address_in_arena)
variable {r : Request} {f : Stack} {a : Region} {m t u : Arm64.Memory}

structure Immutable (r : Request) (f : Stack) (a : Region) : Prop where
  valid : a.Valid
  away : f.area.Disjoint a
  frozen : ∀ p, a.Contains p → ¬r.writable p

theorem Layout.length_same (l : Layout r f) (h : Outside f.area m t) :
    t.read64 r.count = m.read64 r.count := by
  simpa [Request.length] using load_same r.length l.valid.length 0 (by change 8 ≤ 8;decide)
    (fun p hp => h p (l.apart p (.inl (.inr hp))))

theorem Immutable.word (aok : Immutable r f a) (h : Outside f.area m t) (n : a.bytes = 8) :
    t.read64 a.base = m.read64 a.base := by
  simpa using load_same a aok.valid 0 (by omega)
    (fun p hp => h p (fun ha => aok.away p ⟨ha,hp⟩))

theorem arena_eq (r : Request) : arena r.vals r.k 144 = r.state := by
  rw [arena,Request.state,Request.n,Nat.mul_comm]

theorem Layout.reversed (l : Layout r f) (h : Outside f.area m t)
    (rev : Reversed r.state t u r.k) : Reversed r.state m u r.k := by
  have eq : entries (bits := r.k) (stride := 144) r.vals t.read8 =
      entries r.vals m.read8 := by
    funext i j
    have hit := address_in_arena (base := r.vals) (by rw [arena_eq];exact l.valid.state) i j
    rw [arena_eq] at hit
    have same := h _ (l.apart _ (.inr hit))
    simp only [entries,Arm64.Memory.read8,same]
  unfold Reversed at *
  rw [rev]
  exact congrArg _ eq

#print axioms Layout.reversed
end Crypto.Kzg.G1Fft
