import Proofs.BlsMillerLoop.Accumulator

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open Crypto.Poly1305 (Word)
open Crypto.BlsMiller (readQ readP Layout Inputs)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.BlsFp6Mul (reduced fromFp6 toFp6 fromFp2)
open Crypto.BlsG2Double (readPoint pointValue coordinates decode)
open EthLib.Cryptography.Bls (Fp6)

def readPair (m : Arm64.Memory) (p : Word) : Pair :=
  ⟨readQ m p, readP m (p+192#64)⟩

structure Pair.Valid (x : Pair) : Prop where
  qx : BlsG2Neg.ValidCoordinate x.q.x
  qy : BlsG2Neg.ValidCoordinate x.q.y
  px : BlsFpNeg.Valid x.p.x
  py : BlsFpNeg.Valid x.p.y

def HasPoint (m : Arm64.Memory) (t : Word) (q : G2) : Prop :=
  pointValue m t = coordinates q

structure Stored (m : Arm64.Memory) (p : Word) (r : Row) : Prop where
  pair : readPair m p = r.input
  valid : r.input.Valid
  point : HasPoint m (p + 288#64) r.point

variable {m : Arm64.Memory} {p t : Word} {q : G2} {r : Row}

theorem HasPoint.valid (h : HasPoint m t q) : BlsG2Neg.Valid (readPoint m t) := by
  have hr := (BlsG2Double.point_value m t).symm.trans h
  have x := congrArg Prod.fst hr
  have y := congrArg (fun a => a.2.1) hr
  have z := congrArg (fun a => a.2.2) hr
  have good (u : BlsFp2Add.Element) (a : Fp2) (v : BlsG2Double.representative u = fromFp2 a) :
      BlsG2Neg.ValidCoordinate u := by
    change reduced (BlsG2Double.representative u)
    rw [v]
    exact ⟨a.c0.lt,a.c1.lt⟩
  exact ⟨good _ q.x x, good _ q.y y, good _ q.z z⟩

def asSix (q : G2) : Fp6 := ⟨q.x,q.y,q.z⟩
def asPoint (x : Fp6) : G2 := ⟨x.c0,x.c1,x.c2⟩

theorem point_view (m : Arm64.Memory) (t : Word) :
    decode (readPoint m t) = asPoint (toFp6 (readFp6 m t).bytes) := by
  unfold readFp6 BlsFp6Neg.gatherFp6 BlsFp6Neg.coefficientRegion
  simp only [show BlsFp6Neg.coefficientOffset 0 = 0#64 by rfl,BitVec.add_zero]
  rfl

theorem HasPoint.decode_eq (h : HasPoint m t q) : decode (readPoint m t) = q := by
  have v : (readFp6 m t).values = fromFp6 (asSix q) := (view_six m t).trans h
  rw [point_view,recover v]
  rfl

theorem Stored.arguments (h : Stored m p r) :
    readQ m p = r.input.q ∧ readP m (p+192#64) = r.input.p := by
  have x := h.pair
  unfold readPair at x
  generalize r.input = v at x ⊢
  cases v
  exact Pair.mk.inj x

theorem pair_scalar (a : BlsFp2Add.Coefficients)
    (h : BlsFpNeg.Valid a.bytes.c0 ∧ BlsFpNeg.Valid a.bytes.c1) : reduced a.values := by
  simpa only [BlsFpNeg.Valid,BlsFp2Add.Coefficients.bytes,BlsFpNeg.ofLE_words,
    reduced,BlsFp2Add.Coefficients.values] using h

theorem Stored.scalar (h : Stored m p r) : reduced (readFp2 m (p+192#64)).values := by
  have valid : BlsFpNeg.Valid r.input.p.x ∧ BlsFpNeg.Valid r.input.p.y := ⟨h.valid.px,h.valid.py⟩
  rw [← h.arguments.2] at valid
  apply pair_scalar
  exact valid

theorem Stored.inputs (h : Stored m p r) {l : Layout}
    (ht : l.t = p+288#64) (hp : l.p = p+192#64) (hq : l.addition = true → l.q = p) :
    Inputs l m := by
  have h' := h.valid
  rw [← h.pair] at h'
  refine ⟨ht.symm ▸ h.point.valid, ?_, ?_, ?_⟩
  · rw [BlsMiller.scalarValue,hp]
    exact h.scalar
  · intro add;rw [hq add];exact h'.qx
  · intro add;rw [hq add];exact h'.qy

theorem Stored.double (h : Stored m p r) :
    BlsMillerDouble.reference (readPoint m (p+288#64)) (readP m (p+192#64)) =
      (step false r).native := by
  have eq : readP m (p+192#64) = r.input.p := h.arguments.2
  rw [BlsMillerDouble.reference,h.point.decode_eq,eq]
  rfl

theorem Stored.add (h : Stored m p r) :
    BlsMillerAdd.reference (readPoint m (p+288#64)) (readQ m p) (readP m (p+192#64)) =
      (step true r).native := by
  have eq : readP m (p+192#64) = r.input.p := h.arguments.2
  have eq' : readQ m p = r.input.q := h.arguments.1
  rw [BlsMillerAdd.reference,h.point.decode_eq,eq,eq']
  rfl

theorem Stored.advance_with {out : Arm64.Memory} {add : Bool} {b : Word} (h : Stored m p r)
    (kept : readPair out p = readPair m p)
    (pt : pointValue out (p+288#64) = (step add r).native.point)
    (coeff : pointValue out b = (step add r).native.line) :
    Stored out p (advance add r) ∧ HasLine out b (step add r) :=
  ⟨⟨kept.trans h.pair,h.valid,pt⟩,coeff⟩

#print axioms HasPoint.valid
#print axioms point_view
#print axioms HasPoint.decode_eq
#print axioms Stored.arguments
#print axioms pair_scalar
#print axioms Stored.scalar
#print axioms Stored.inputs
#print axioms Stored.double
#print axioms Stored.add
#print axioms Stored.advance_with

end Crypto.BlsMillerLoop
