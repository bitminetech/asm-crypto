import Proofs.BlsMiller.MemoryPlan
import Proofs.BlsG2Double.ZeroWords

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

namespace Crypto.BlsMiller

open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG2Double (Pair Coordinates decode readPoint pointValue bytes_value representative coordinate_roundtrip)
open Crypto.BlsFp6Mul (fromFp fromFp2 fromFp_toFp reduced)
open EthLib.Cryptography.Bls (Fp Fp2 G2)

def readP (m : Arm64.Memory) (p : Word) : G1Xy :=
  let a := (readFp2 m p).bytes
  ⟨a.c0, a.c1⟩

def readQ (m : Arm64.Memory) (q : Word) : G2Xy :=
  ⟨(readFp2 m q).bytes, (readFp2 m (q + 96#64)).bytes⟩

def point (l : Layout) (m : Arm64.Memory) : G2 := decode (readPoint m l.t)
def scalars (l : Layout) (m : Arm64.Memory) := (readP m l.p).decode
def affine (l : Layout) (m : Arm64.Memory) : Option (Fp2 × Fp2) :=
  if l.addition then some (readQ m l.q).decode else none

structure Inputs (l : Layout) (m : Arm64.Memory) : Prop where
  state : BlsG2Neg.Valid (readPoint m l.t)
  scalar : reduced (scalarValue l m)
  qx : l.addition = true → BlsG2Neg.ValidCoordinate (readQ m l.q).x
  qy : l.addition = true → BlsG2Neg.ValidCoordinate (readQ m l.q).y

variable {l : Layout} {m : Arm64.Memory}

theorem Inputs.scalar_decode (h : Inputs l m) :
    scalarValue l m = (fromFp (scalars l m).1, fromFp (scalars l m).2) := by
  simp only [scalars, readP, G1Xy.decode, BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words,
    fromFp_toFp, scalarValue, BlsFp2Add.Coefficients.values]
  exact Prod.ext (Nat.mod_eq_of_lt h.scalar.1).symm (Nat.mod_eq_of_lt h.scalar.2).symm

theorem Inputs.z (h : Inputs l m) :
    fromFp2 (point l m).z = (readFp2 m (l.t + 192#64)).values :=
  (coordinate_roundtrip _ h.state.2.2).trans (bytes_value _)

theorem Inputs.infinity (h : Inputs l m) :
    let z := readFp2 m (l.t + 192#64)
    EthLib.Cryptography.FieldOps.isZero (point l m).z =
      ((z.c0.orReduce ||| z.c1.orReduce) == 0#64) := by
  dsimp only
  rw [BlsG2Double.zero_predicate, h.z, BlsG2Double.zero_components]
  rfl

theorem Inputs.initial (h : Inputs l m) :
    View l m (fromFp (scalars l m).1, fromFp (scalars l m).2)
      (encode (before (point l m) (affine l m))) := by
  refine ⟨h.scalar_decode, ?_⟩
  intro k x hx
  cases k <;> simp only [encode, before, Option.map_none, Option.map_some, Option.some.injEq,
    reduceCtorEq] at hx
  · subst x
    refine ⟨by simp [Layout.fits, Layout.bank, Slot.index, Slot.bank], ?_⟩
    change (readFp2 m (l.t + 0#64)).values = _
    rw [BitVec.add_zero]
    exact ((coordinate_roundtrip _ h.state.1).trans (bytes_value _)).symm
  · subst x
    exact ⟨by simp [Layout.fits, Layout.bank, Slot.index, Slot.bank], ((coordinate_roundtrip _ h.state.2.1).trans (bytes_value _)).symm⟩
  · subst x
    exact ⟨by simp [Layout.fits, Layout.bank, Slot.index, Slot.bank], h.z.symm⟩
  · cases add : l.addition <;> simp only [affine, add, Bool.false_eq_true, ↓reduceIte,
      Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hx
    subst x
    refine ⟨by simp [Layout.fits, Layout.bank, Slot.index, Slot.bank, add], ?_⟩
    change (readFp2 m (l.q + 0#64)).values = _
    rw [BitVec.add_zero]
    exact ((coordinate_roundtrip _ (h.qx add)).trans (bytes_value _)).symm
  · cases add : l.addition <;> simp only [affine, add, Bool.false_eq_true, ↓reduceIte,
      Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hx
    subst x
    exact ⟨by simp [Layout.fits, Layout.bank, Slot.index, Slot.bank, add],
      ((coordinate_roundtrip _ (h.qy add)).trans (bytes_value _)).symm⟩

variable {p : Pair} {slots : Slot → Option Pair} {c : Coordinates}

theorem View.line (v : View l m p slots) (eq : readLine slots = some c) :
    pointValue m l.line = c := by
  cases ha : slots .c0 <;> cases hb : slots .c2 <;> cases hd : slots .c3 <;>
    simp [readLine, ha, hb, hd] at eq
  rename_i a b d
  subst c
  have h := (v.read _ _ ha).2
  change (readFp2 m (l.line + 0#64)).values = a at h
  rw [BitVec.add_zero] at h
  exact Prod.ext h (Prod.ext (v.read _ _ hb).2 (v.read _ _ hd).2)

def pending (l : Layout) (m : Arm64.Memory) (last : Slot) : Coordinates :=
  ((readFp2 m l.t).values, (readFp2 m (l.t + 96#64)).values, slotValue l m last)

theorem View.state (v : View l m p slots) {last : Slot} (eq : readState last slots = some c) :
    pending l m last = c := by
  cases ha : slots .x <;> cases hb : slots .y <;> cases hd : slots last <;>
    simp [readState, ha, hb, hd] at eq
  rename_i a b d
  subst c
  have h := (v.read _ _ ha).2
  change (readFp2 m (l.t + 0#64)).values = a at h
  rw [BitVec.add_zero] at h
  exact Prod.ext h (Prod.ext (v.read _ _ hb).2 (v.read _ _ hd).2)

#print axioms Inputs.scalar_decode
#print axioms Inputs.z
#print axioms Inputs.infinity
#print axioms Inputs.initial
#print axioms View.line
#print axioms View.state

end Crypto.BlsMiller
