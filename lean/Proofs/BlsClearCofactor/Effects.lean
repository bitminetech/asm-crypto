import Proofs.BlsClearCofactor.Layout

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

namespace Crypto.BlsClearCofactor

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 blsX)
open EthLib.Cryptography.Bls.HashToCurve (c1Psi c2Psi c1Psi2 psi psi2 mulNegX clearCofactor)
open Crypto.BlsG2Mul (Valid toPoint twist two_ne)
open Crypto.BlsG2MulNegX (positive negative)

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Holds)

/-- The return value in memory, expressed at the machine argument addresses. -/
def Value (m m' : Arm64.Memory) (x y z : Word) : Callee → Prop
  | .signed => Holds m' y (positive (decode (readPoint m x))) ∧
               Holds m' z (negative (decode (readPoint m x)))
  | .psi => BlsPsi2.readState m' y = BlsPsi.reference (BlsPsi2.readPoint m x)
  | .psi2 => BlsPsi2.readState m' x = BlsPsi2.reference (BlsPsi2.readPoint m x)
  | .double => pointValue m' y = BlsG2Double.reference (readPoint m x)
  | .neg => BlsG2Neg.EthLibResult (BlsG2Neg.pointAt m x) (BlsG2Neg.pointAt m' y)
  | .add => pointValue m' z = BlsG2Add.reference (readPoint m x) (readPoint m y)

def Writes (x y z addr : Word) : Callee → Prop
  | .signed => (pointRegion y).Contains addr ∨ (pointRegion z).Contains addr
  | .psi | .double | .neg => (pointRegion y).Contains addr
  | .psi2 => (pointRegion x).Contains addr
  | .add => (pointRegion z).Contains addr

def Arguments (l : Locations) (x y z : Word) : Op → Prop
  | .signed a b d | .add a b d => x = l a ∧ y = l b ∧ z = l d
  | .psi a d | .double a d | .neg a d => x = l a ∧ y = l d
  | .psi2 a => x = l a

variable {l : Locations} {o : Op} {x y z addr : Word} {m m' : Arm64.Memory}

theorem Arguments.written (h : Arguments l x y z o) (a : Writes x y z addr o.callee) :
    ∃ i, o.writes i = true ∧ (pointRegion (l i)).Contains addr := by
  cases o with
  | signed i j k =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    rcases a with u|v
    · exact ⟨j,by simp [Op.writes],u⟩
    · exact ⟨k,by simp [Op.writes],v⟩
  | add i j k =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨k,by simp [Op.writes,Op.dst],a⟩
  | psi i k | double i k | neg i k =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨k,by simp [Op.writes,Op.dst],a⟩
  | psi2 i =>
    change x = l i at h
    subst x
    exact ⟨i,by simp [Op.writes,Op.dst],a⟩

theorem Arguments.updated {p : G2} {n : Site} (h : Arguments l x y z (op n))
    (tr : Tracks l p n.val m) (res : Value m m' x y z (op n).callee)
    (keep : Preserved l (op n) m m') : Updated l (op n) (contents p n.val) m m' := by
  have legal := (checked n).1
  have src := tr.src (n := n)
  cases e : op n with
  | signed a b d =>
    rw [e] at h src legal res keep
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    simp only [Op.callee,Value] at res
    simp only [Op.src] at src
    rw [src.decode_eq] at res
    exact signed_update keep (Ne.symm legal.1.1.2) res.1 res.2
  | add a b d =>
    rw [e] at h src res keep
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact add_update keep src (tr.right e) res
  | psi a d =>
    rw [e] at h src res keep
    obtain ⟨rfl,rfl⟩ := h
    exact psi_update keep src res
  | double a d =>
    rw [e] at h src res keep
    obtain ⟨rfl,rfl⟩ := h
    exact double_update keep src res
  | neg a d =>
    rw [e] at h src res keep
    obtain ⟨rfl,rfl⟩ := h
    exact neg_update keep src res
  | psi2 a =>
    rw [e] at h src res keep
    change x = l a at h
    subst x
    exact psi2_update keep src res

#print axioms Arguments.updated
end Crypto.BlsClearCofactor
