import Proofs.KzgFft.Index

set_option autoImplicit false
namespace Crypto.Kzg.Fft
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (fftStages fftStage)

/-- PC and public loop counters at instruction-block boundaries. -/
inductive Phase where
  | guard (depth multiplier : Nat)
  | butterfly (depth multiplier index : Nat)
  | nextStage (depth multiplier : Nat)
  | mode
  | normalize (index : Nat)
  | done

def nextPair (k d m j : Nat) : Phase :=
  if j+1 < 2^k/2 then .butterfly d m (j+1) else .nextStage d m

def nextScale (k j : Nat) : Phase :=
  if j+1 < 2^k then .normalize (j+1) else .done

/-- Each instantiation pairs two native states. A single list of observations
    must witness both executions, including callee observations. -/
structure Loop (k : Nat) (S E : Type) where
  inverse : Bool
  roots : Bool → Vector Fr (2^k)
  data : S → Bool → Cells
  atPhase : S → Phase → Prop
  path : S → List E → S → Prop
  cost : Nat
  append : ∀ {s t u a b}, path s a t → path t b u → path s (a ++ b) u

variable {k : Nat} {S E : Type} {L : Loop k S E} {s t u : S} {d m j h p q : Nat}
abbrev Samples (k : Nat) := Bool → Vector Fr (2^k)

namespace Loop

def Run (L : Loop k S E) (s t : S) (n : Nat) :=
  ∃ e, L.path s e t ∧ e.length ≤ n * L.cost

theorem Run.thenRun (a : L.Run s t p) (b : L.Run t u q) : L.Run s u (p+q) := by
  obtain ⟨e,pe,le⟩ := a
  obtain ⟨f,pf,lf⟩ := b
  exact ⟨e++f,L.append pe pf,by rw [List.length_append,Nat.add_mul];exact Nat.add_le_add le lf⟩

theorem Run.weaken (a : L.Run s t p) (bound : p ≤ q) : L.Run s t q := by
  obtain ⟨e,path,size⟩ := a
  exact ⟨e,path,size.trans (Nat.mul_le_mul_right _ bound)⟩

def Holds (L : Loop k S E) (s : S) (x : Samples k) :=
  ∀ b, Represents (L.data s b) (x b)

def Stage (L : Loop k S E) (s : S) (x : Samples k) (size : 2^k = m*(2*h)) (j : Nat) :=
  ∀ b, PartialStage (table (L.roots b) L.inverse) (x b) size j (L.data s b)

def Scaling (L : Loop k S E) (s : S) (x : Samples k) (j : Nat) :=
  ∀ b, PartialNormalize (x b) j (L.data s b)

def EqData (L : Loop k S E) (s t : S) :=
  ∀ b i, i < 2^k → L.data t b i = L.data s b i

theorem Holds.move {x : Samples k} (a : L.Holds s x) (e : L.EqData s t) : L.Holds t x :=
  fun b i h => (e b i h).trans (a b i h)

structure Steps (L : Loop k S E) : Prop where
  openStage : ∀ {s d m}, L.atPhase s (.guard d m) → 0 < m →
    ∃ t, L.Run s t 1 ∧ L.atPhase t (.butterfly d m 0) ∧ L.EqData s t
  pair : ∀ {s d m j} {x : Samples k} (size : 2^k = m*(2*2^d)), j < m*2^d →
    L.atPhase s (.butterfly d m j) → L.Stage s x size j →
    ∃ t, L.Run s t 1 ∧ L.atPhase t (nextPair k d m j) ∧ L.Stage t x size (j+1)
  advance : ∀ {s d m}, L.atPhase s (.nextStage d m) →
    ∃ t, L.Run s t 1 ∧ L.atPhase t (.guard (d+1) (m/2)) ∧ L.EqData s t
  finish : ∀ {s}, L.atPhase s (.guard k 0) →
    ∃ t, L.Run s t 1 ∧ L.atPhase t .mode ∧ L.EqData s t
  forward : ∀ {s}, L.atPhase s .mode → L.inverse = false →
    ∃ t, L.Run s t 1 ∧ L.atPhase t .done ∧ L.EqData s t
  backward : ∀ {s}, L.atPhase s .mode → L.inverse = true →
    ∃ t, L.Run s t 1 ∧ L.atPhase t (.normalize 0) ∧ L.EqData s t
  scale : ∀ {s j} {x : Samples k}, j < 2^k → L.atPhase s (.normalize j) → L.Scaling s x j →
    ∃ t, L.Run s t 1 ∧ L.atPhase t (nextScale k j) ∧ L.Scaling t x (j+1)

theorem Steps.inner (steps : L.Steps) {s : S} {j : Nat} {x : Samples k} (size : 2^k = m*(2*2^d))
    (hj : j < m*2^d) (atJ : L.atPhase s (.butterfly d m j)) (a : L.Stage s x size j) :
    ∃ t, L.Run s t (m*2^d-j) ∧ L.atPhase t (.nextStage d m) ∧
      L.Holds t (fun b => fftStage (table (L.roots b) L.inverse) (x b) m (2^d) size) := by
  have count : 2^k/2 = m*2^d := by
    rw [size,← Nat.mul_assoc,Nat.mul_comm m 2,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨t,path,after,result⟩ := steps.pair size hj atJ a
  rw [nextPair,count] at after
  split at after
  next more =>
    obtain ⟨u,rest,done,out⟩ := steps.inner size more after result
    exact ⟨u,(path.thenRun rest).weaken (by omega),done,out⟩
  next last =>
    rw [show j+1 = m*2^d by omega] at result
    exact ⟨t,path.weaken (by omega),after,fun b => (result b).finish⟩
termination_by m*2^d-j

end Loop
end Crypto.Kzg.Fft
