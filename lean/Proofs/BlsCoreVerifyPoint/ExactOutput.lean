import Proofs.BlsHashToG2Point.Pipeline

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

namespace Crypto.BlsHashToG2Point
open Crypto.Baseline (Address)
open Crypto.BlsG2Double (readPoint point_value representative)
open Crypto.BlsG2Mul (Holds)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)
open EthLib.Cryptography.Bls (Fp2)

variable {l : Layout} {m n : Arm64.Memory} {code : Address} {i : Phase}

/-- The actual Montgomery representative selected by the two deterministic maps and clearing. -/
def ExactOutput (l : Layout) (m : Arm64.Memory) :=
  ∃ a b, Roots l a b ∧ Holds m l.point (BlsClearCofactor.reference (sum a b))

theorem ExactOutput.step (active : 0 < i.remaining) (data : i.Data l m)
    (effect : i.Effect l m n code) (done : i.advance l = .success) : ExactOutput l n := by
  have clear : i = .clear := by
    cases i <;> simp [Phase.remaining,Phase.advance] at active done ⊢
    all_goals split at done <;> contradiction
  subst i
  obtain ⟨a,b,h⟩ := (show ∃ a b, Added l m a b from data)
  have cleared : l.cleared m n := effect
  unfold Layout.cleared at cleared
  rw [h.value.decode_eq] at cleared
  exact ⟨a,b,h.toRoots,cleared⟩

theorem equal_coordinate {a b : BlsFp2Add.Element} (h : representative a = representative b) :
    a = b := by
  have eq (x y : BlsFpNeg.FieldElement) (e : ofLE x = ofLE y) : x = y := by
    simpa only [toLE_ofLE] using congrArg (toLE 48) e
  obtain ⟨x,y⟩ := Prod.mk.inj h
  exact congr (congrArg BlsFp2Add.Element.mk (eq _ _ x)) (eq _ _ y)

theorem ExactOutput.unique (x : ExactOutput l m) (y : ExactOutput l n) :
    readPoint m l.point = readPoint n l.point := by
  obtain ⟨a,b,f,p⟩ := x
  obtain ⟨a',b',g,q⟩ := y
  have ea := Except.ok.inj (f.first.symm.trans g.first)
  have eb := Except.ok.inj (f.second.symm.trans g.second)
  subst a' b'
  unfold Holds at p q
  have v := p.trans q.symm
  rw [point_value,point_value] at v
  obtain ⟨u,w,z⟩ := Prod.mk.inj v |>.imp_right Prod.mk.inj
  have h := congr (congr (congrArg BlsG2Neg.Point.mk (equal_coordinate u)) (equal_coordinate w))
    (equal_coordinate z)
  exact h

#print axioms ExactOutput.step
#print axioms equal_coordinate
#print axioms ExactOutput.unique

end Crypto.BlsHashToG2Point
