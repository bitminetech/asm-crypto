import Proofs.BlsHashToG2Point.Pipeline

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

/-- Each architecture supplies its concrete run relation. The state may include
    an environment, a clock and the current processor as well as the serial CPU. -/
structure PhaseRunner (σ ε : Type) where
  run : σ → List ε → σ → Prop
  append : ∀ {s t u e f}, run s e t → run t f u → run s (e ++ f) u
  cursor : Phase → σ → Prop
  finished : σ → Prop
  stepBound : Nat
  exitBound : Nat

namespace PhaseRunner

variable {σ ε : Type} (d : PhaseRunner σ ε)

def Step (l : Layout) : Prop :=
  ∀ {i s t}, 0 < Phase.remaining i → d.cursor i s → d.cursor i t →
    ∃ u v e, e.length ≤ d.stepBound ∧ d.run s e u ∧ d.run t e v ∧
      d.cursor (i.advance l) u ∧ d.cursor (i.advance l) v

def Finish : Prop :=
  ∀ {i s t}, Phase.remaining i = 0 → d.cursor i s → d.cursor i t →
    ∃ u v e, e.length ≤ d.exitBound ∧ d.run s e u ∧ d.run t e v ∧
      d.finished u ∧ d.finished v

theorem drive {l : Layout} (advance : d.Step l) (exit : d.Finish)
    (budget : Nat) {i : Phase} {s t : σ} (fit : i.remaining ≤ budget)
    (left : d.cursor i s) (right : d.cursor i t) :
    ∃ u v e, e.length ≤ budget * d.stepBound + d.exitBound ∧ d.run s e u ∧
      d.run t e v ∧ d.finished u ∧ d.finished v := by
  induction budget generalizing i s t with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add]
    exact exit (Nat.eq_zero_of_le_zero fit) left right
  | succ n ih =>
    by_cases stop : i.remaining = 0
    · obtain ⟨u,v,e,b,r,w,x,y⟩ := exit stop left right
      exact ⟨u,v,e,Nat.le_trans b (Nat.le_add_left _ _),r,w,x,y⟩
    have live : 0 < i.remaining := Nat.pos_of_ne_zero stop
    obtain ⟨a,b,e,size,head,head',next,next'⟩ := advance live left right
    have decreases := Phase.decrease l i live
    obtain ⟨u,v,f,bound,tail,tail',x,y⟩ := ih (i := i.advance l) (by omega) next next'
    refine ⟨u,v,e ++ f,?_,d.append head tail,d.append head' tail',x,y⟩
    rw [List.length_append,Nat.succ_mul]
    omega

theorem suffix {l : Layout} (advance : d.Step l) (exit : d.Finish)
    {s t : σ} (left : d.cursor .field0 s) (right : d.cursor .field0 t) :
    ∃ u v e, e.length ≤ 10 * d.stepBound + d.exitBound ∧ d.run s e u ∧
      d.run t e v ∧ d.finished u ∧ d.finished v :=
  d.drive advance exit 10 (Nat.le_refl _) left right

end PhaseRunner

#print axioms PhaseRunner.drive
#print axioms PhaseRunner.suffix

end Crypto.BlsHashToG2Point
