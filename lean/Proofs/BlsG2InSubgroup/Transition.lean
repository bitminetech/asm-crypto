import Proofs.BlsG2InSubgroup.Plan

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

namespace Crypto.BlsG2InSubgroup

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 blsX)
open EthLib.Cryptography.Bls.HashToCurve (c1Psi c2Psi c1Psi2 psi psi2 mulNegX clearCofactor)
open Crypto.BlsG2Mul (Valid toPoint twist two_ne)
open Crypto.BlsG2MulNegX (positive negative)

open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Double (pointRegion readPoint pointValue decode coordinates)
open Crypto.Poly1305 (Word)
open Slot
open Crypto.BlsClearCofactor (psi_output psi2_output)

abbrev Locations := Slot → Word

def Tracks (l : Locations) (p : G2) (n : Nat) (m : Arm64.Memory) :=
  ∀ i, initialized n i = true → Holds m (l i) (contents p n i)

structure Updated (l : Locations) (o : Op) (v : Bank) (m m' : Arm64.Memory) : Prop where
  written : ∀ i, o.writes i = true → Holds m' (l i) (o.value v i)
  keep : ∀ i, (o.callee = .signed → i ≠ .result) → o.writes i = false → ∀ addr, (pointRegion (l i)).Contains addr →
    m'.cells addr = m.cells addr

variable {l : Locations} {p : G2} {m m' : Arm64.Memory} {n : Site}

theorem begin_tracking (h : Holds m (l input) p) : Tracks l p 0 m := by
  intro i a
  have e : i = input := by simpa only [initialized,beq_iff_eq] using a
  subst i
  exact h

theorem Tracks.src (h : Tracks l p n.val m) :
    Holds m (l (op n).src) (contents p n.val (op n).src) := by
  apply h
  have ok := (checked n).2
  simp only [Op.ready,Bool.and_eq_true] at ok
  exact ok.1

theorem Tracks.right (h : Tracks l p n.val m) {a b d : Slot}
    (eq : op n = .add a b d) : Holds m (l b) (contents p n.val b) := by
  apply h
  have ok := (checked n).2
  rw [eq] at ok
  simp only [Op.ready,Bool.and_eq_true] at ok
  exact ok.2

theorem Tracks.advance (h : Tracks l p n.val m) (valid : ∀ i, (pointRegion (l i)).Valid)
    (step : Updated l (op n) (contents p n.val) m m') : Tracks l p (n.val+1) m' := by
  intro i here
  rw [init_next] at here
  rw [next_value]
  by_cases written : (op n).writes i = true
  · rw [if_pos written];exact step.written i written
  · rw [if_neg written]
    rw [Bool.or_eq_true] at here
    have live := here.resolve_left written
    have safe : ∀ (j : Site) (r : Slot), initialized j.val r = true →
        (op j).callee = .signed → r ≠ .result := by
      intro j r; cases r <;> revert j <;> decide +kernel
    exact (h i live).preserve (valid i) (step.keep i (safe n i live) (Bool.eq_false_iff.mpr written))

theorem Tracks.final (h : Tracks l p 3 m) : Holds m (l result) (residual p) := by
  rw [← final_value]
  exact h result (by decide +kernel)

def Preserved (l : Locations) (o : Op) (m m' : Arm64.Memory) :=
  ∀ i, (o.callee = .signed → i ≠ .result) → o.writes i = false → ∀ addr, (pointRegion (l i)).Contains addr → m'.cells addr = m.cells addr

variable {o : Op} {v : Bank} {a b d : Slot}

theorem single (keep : Preserved l o m m') (writes : ∀ i, o.writes i = true → i = d)
    (h : Holds m' (l d) (o.value v d)) : Updated l o v m m' := by
  refine ⟨?_,keep⟩
  intro i hi
  rw [writes i hi];exact h

theorem signed_update (keep : Preserved l (.signed a b d) m m') (distinct : d ≠ b)
    (plus : Holds m' (l b) (positive (v a))) (minus : Holds m' (l d) (negative (v a))) :
    Updated l (.signed a b d) v m m' := by
  refine ⟨?_,keep⟩
  intro i hi
  simp only [Op.writes,Bool.or_eq_true,beq_iff_eq] at hi
  rcases hi with rfl|rfl
  · simpa only [Op.value,if_true] using plus
  · simpa only [Op.value,if_neg distinct] using minus

theorem add_update (keep : Preserved l (.add a b d) m m')
    (left : Holds m (l a) (v a)) (right : Holds m (l b) (v b))
    (h : pointValue m' (l d) = BlsG2Add.reference (readPoint m (l a)) (readPoint m (l b))) :
    Updated l (.add a b d) v m m' :=
  single (d := d) keep (fun _ e => beq_iff_eq.mp e) (left.add right h)

theorem double_update (keep : Preserved l (.double a d) m m') (h : Holds m (l a) (v a))
    (out : pointValue m' (l d) = BlsG2Double.reference (readPoint m (l a))) :
    Updated l (.double a d) v m m' :=
  single (d := d) keep (fun _ e => beq_iff_eq.mp e) (h.double out)

theorem neg_update (keep : Preserved l (.neg a d) m m') (h : Holds m (l a) (v a))
    (out : BlsG2Neg.EthLibResult (BlsG2Neg.pointAt m (l a)) (BlsG2Neg.pointAt m' (l d))) :
    Updated l (.neg a d) v m m' :=
  single (d := d) keep (fun _ e => beq_iff_eq.mp e) (BlsG2MulNegX.neg_output h out)

theorem psi_update (keep : Preserved l (.psi a d) m m') (h : Holds m (l a) (v a))
    (out : BlsPsi2.readState m' (l d) = BlsPsi.reference (BlsPsi2.readPoint m (l a))) :
    Updated l (.psi a d) v m m' :=
  single (d := d) keep (fun _ e => beq_iff_eq.mp e) (psi_output h out)

theorem psi2_update (keep : Preserved l (.psi2 a) m m') (h : Holds m (l a) (v a))
    (out : BlsPsi2.readState m' (l a) = BlsPsi2.reference (BlsPsi2.readPoint m (l a))) :
    Updated l (.psi2 a) v m m' :=
  single (d := a) keep (fun _ e => beq_iff_eq.mp e) (psi2_output h out)

#print axioms Tracks.advance
#print axioms Tracks.final
end Crypto.BlsG2InSubgroup
