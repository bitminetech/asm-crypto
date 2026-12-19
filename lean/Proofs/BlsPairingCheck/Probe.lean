import Proofs.BlsPairingCheck.Copy

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp6Neg (readFp2)

inductive Probe where
  | left | right | tail
  deriving DecidableEq

def Probe.words : Probe → Nat
  | .left => 6
  | .right => 12
  | .tail => 66

def Probe.base (l : Layout) (i : Nat) : Probe → Word
  | .left => l.current i + 96#64
  | .right => l.current i + 336#64
  | .tail => l.work + 624#64

def Probe.allowed (l : Layout) (i : Nat) (q : Probe) : Prop :=
  q ≠ .tail → i < l.count

def reduceWords (m : Arm64.Memory) (a : Word) : Nat → Word
  | 0 => 0#64
  | j+1 => reduceWords m a j ||| m.read64 (word a j)

def Probe.result (q : Probe) (l : Layout) (i : Nat) (m : Arm64.Memory) :=
  reduceWords m (q.base l i) q.words == 0#64

variable {l : Layout} {s : Region} {i j : Nat} {m : Arm64.Memory} {q : Probe}

theorem reduce_zero (a : Word) (n : Nat) :
    reduceWords m a n = 0#64 ↔ ∀ j < n, m.read64 (word a j) = 0#64 := by
  induction n with
  | zero => simp [reduceWords]
  | succ n ih =>
    rw [reduceWords,BitVec.or_eq_zero_iff,ih]
    exact ⟨fun ⟨h,w⟩ j hj => if eq : j = n then eq.symm ▸ w else h j (by omega),
      fun h => ⟨fun j hj => h j (by omega),h n (by omega)⟩⟩

theorem left_result (l : Layout) (i : Nat) (m : Arm64.Memory) :
    Probe.left.result l i m = leftZero m (l.current i) := by
  simp [Probe.result,Probe.words,Probe.base,reduceWords,word,leftZero,readWords,Words.orReduce]

theorem right_result (l : Layout) (i : Nat) (m : Arm64.Memory) :
    Probe.right.result l i m = rightZero m (l.current i) := by
  simp [Probe.result,Probe.words,Probe.base,reduceWords,word,rightZero,readFp2,readWords,Words.orReduce,
    BitVec.or_assoc,BitVec.add_assoc]

structure ReadSpan (l : Layout) (s : Region) (a : Word) (n : Nat) : Prop where
  valid : (⟨a,8*n⟩ : Region).Valid
  aligned : a.toNat % 8 = 0
  inside : ∀ p, (⟨a,8*n⟩ : Region).Contains p → borrowed l s p

theorem Frame.probe (v : Frame l s) (h : q.allowed l i) :
    ReadSpan l s (q.base l i) q.words := by
  cases q with
  | left =>
    have w := (v.input_window (h (by decide))).part 96 48 (by change _ ≤ 432; decide) (by decide) (by decide)
    exact ⟨w.valid,w.aligned,fun p hit => .inl (w.inside p hit)⟩
  | right =>
    have w := (v.input_window (h (by decide))).part 336 96 (by change _ ≤ 432; decide) (by decide) (by decide)
    exact ⟨w.valid,w.aligned,fun p hit => .inl (w.inside p hit)⟩
  | tail =>
    have w := v.work_window.part 624 528 (by change _ ≤ 4608; decide) (by decide) (by decide)
    exact ⟨w.valid,w.aligned,fun p hit => .inr (.inr (.inl (w.inside p hit)))⟩

theorem ReadSpan.at_word {a : Word} {n : Nat} (r : ReadSpan l s a n) (hj : j < n) :
    ReadSpan l s (word a j) 1 := by
  have w : Window ⟨a,8*n⟩ ⟨a,8*n⟩ := ⟨r.valid,fun _ h => h,r.aligned⟩
  have x := w.part (8*j) 8 (by change _ ≤ 8*n;omega) (by decide) (by omega)
  exact ⟨x.valid,x.aligned,fun p hit => r.inside p (x.inside p hit)⟩

#print axioms reduce_zero
#print axioms left_result
#print axioms right_result
#print axioms Frame.probe
#print axioms ReadSpan.at_word

end Crypto.BlsPairingCheck
