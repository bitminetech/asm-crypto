import Proofs.KzgG1Fft.Stage
import Proofs.KzgFft.Index

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.G1Fft
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.Fft (stageSize half_count)

/-- Stage depth, current twiddle stride and butterfly ordinal are public. -/
inductive Phase where
  | guard (depth multiplier : Nat)
  | butterfly (depth multiplier index : Nat)
  | nextStage (depth multiplier : Nat)
  | done

def nextPair (k d m j : Nat) : Phase :=
  if j+1 < 2^k/2 then .butterfly d m (j+1) else .nextStage d m

/-- The two independent inputs share one trace, including every nested call. -/
structure Loop (k : Nat) (S E : Type) where
  src : Bool → Nat → Point
  roots : Bool → Nat → Fr
  data : S → Bool → Nat → Point
  canonical : S → Bool → Prop
  atPhase : S → Phase → Prop
  path : S → List E → S → Prop
  cost : Nat
  append : ∀ {s t u a b}, path s a t → path t b u → path s (a ++ b) u

variable {k : Nat} {S E : Type} {L : Loop k S E} {s t u : S} {d m j p q : Nat}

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

def Holds (L : Loop k S E) (s : S) (m d : Nat) :=
  ∀ b, L.canonical s b ∧ Layer (L.src b) (L.roots b) (2^k) m d (L.data s b)

def Stage (L : Loop k S E) (s : S) (m d j : Nat) :=
  ∀ b, L.canonical s b ∧ Partial (L.src b) (L.roots b) (2^k) m d j (L.data s b)

def EqData (L : Loop k S E) (s t : S) :=
  ∀ b, (L.canonical s b → L.canonical t b) ∧ ∀ i, i < 2^k → L.data t b i = L.data s b i

theorem Holds.move (a : L.Holds s m d) (eq : L.EqData s t) : L.Holds t m d := by
  intro b
  refine ⟨(eq b).1 (a b).1,?_⟩
  intro i hi
  rw [(eq b).2 i hi]
  exact (a b).2 i hi

structure Steps (L : Loop k S E) : Prop where
  openStage : ∀ {s d m}, L.atPhase s (.guard d m) → 0 < m → m < 2^64 →
    ∃ t, L.Run s t 1 ∧ L.atPhase t (.butterfly d m 0) ∧ L.EqData s t
  pair : ∀ {s d m j}, d+(m+1) = k → j < 2^m * 2^d →
    L.atPhase s (.butterfly d (2^m) j) → L.Stage s m d j →
    ∃ t, L.Run s t 1 ∧ L.atPhase t (nextPair k d (2^m) j) ∧
      ∀ b, L.canonical t b ∧
        Updated (2^k) (2^d) j (L.data s b) (L.data t b) (L.roots b (2^m * (j % 2^d)))
  advance : ∀ {s d m}, L.atPhase s (.nextStage d m) → m < 2^64 →
    ∃ t, L.Run s t 1 ∧ L.atPhase t (.guard (d+1) (m/2)) ∧ L.EqData s t
  finish : ∀ {s}, L.atPhase s (.guard k 0) →
    ∃ t, L.Run s t 1 ∧ L.atPhase t .done ∧ L.EqData s t

theorem Steps.inner (steps : L.Steps) {s : S} {j : Nat} (total : d+(m+1) = k) (hj : j < 2^m * 2^d)
    (entry : L.atPhase s (.butterfly d (2^m) j)) (a : L.Stage s m d j) :
    ∃ t, L.Run s t (2^m * 2^d-j) ∧ L.atPhase t (.nextStage d (2^m)) ∧ L.Holds t m (d+1) := by
  obtain ⟨t,path,after,result⟩ := steps.pair total hj entry a
  have h : L.Stage t m d (j+1) := fun b =>
    ⟨(result b).1,(a b).2.advance (stageSize total) hj (result b).2⟩
  rw [nextPair,← half_count total] at after
  split at after
  next more =>
    obtain ⟨u,rest,done,out⟩ := steps.inner total more after h
    exact ⟨u,(path.thenRun rest).weaken (by omega),done,out⟩
  next last =>
    rw [show j+1 = 2^m * 2^d by omega] at h
    exact ⟨t,path.weaken (by omega),after,fun b => ⟨(h b).1,(h b).2.finish (stageSize total)⟩⟩
termination_by 2^m * 2^d-j

def stageBudget (k a : Nat) := a * (2^k/2 + 2) + 1

theorem Steps.outer (steps : L.Steps) (hk : k < 64) (total : d+m = k)
    (entry : L.atPhase s (.guard d (2^m/2))) (input : L.Holds s m d) :
    ∃ t, L.Run s t (stageBudget k m) ∧ L.atPhase t .done ∧ L.Holds t 0 k := by
  induction m generalizing d s with
  | zero =>
    rw [show d = k by omega] at entry input
    obtain ⟨t,path,mode,fixed⟩ := steps.finish entry
    exact ⟨t,path.weaken (by simp [stageBudget]),mode,input.move fixed⟩
  | succ m ih =>
    rw [Nat.pow_succ',Nat.mul_div_cancel_left _ (by decide)] at entry
    obtain ⟨t,path,first,fixed⟩ := steps.openStage entry (Nat.two_pow_pos _) (Crypto.Kzg.Fft.pow_fit (by omega))
    have hj : 0 < 2^m * 2^d := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have start : L.Stage t m d 0 := fun b =>
      ⟨((input.move fixed) b).1,((input.move fixed) b).2.start⟩
    obtain ⟨u,body,done,out⟩ := steps.inner total hj first start
    obtain ⟨v,advance,more,preserved⟩ := steps.advance done (Crypto.Kzg.Fft.pow_fit (by omega))
    obtain ⟨w,last,mode,final⟩ := ih (show d+1+m = k by omega) more (out.move preserved)
    refine ⟨w,(((path.thenRun body).thenRun advance).thenRun last).weaken ?_,mode,final⟩
    unfold stageBudget
    have half := half_count total
    rw [Nat.succ_mul,half]
    omega

#print axioms Steps.outer
end Loop
end Crypto.Kzg.G1Fft
