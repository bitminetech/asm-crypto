import Proofs.KzgG1Fft.Loop
import Proofs.KzgFft.Values
import Proofs.BlsG1Mul.Representation

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.G1Fft
open Crypto.Baseline (Address Region)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (readPoint pointValue decode coordinates onCurve)
open Crypto.KzgBitReversal (address offset entries reversed Index)
open EthLib.Cryptography.Bls (G1 Fr)

def pointSlot (r : Region) (i : Nat) : Region :=
  Crypto.HMACSHA256.regionSlice r (144*i) 144

def cells (r : Region) (m : Arm64.Memory) (i : Nat) : Point :=
  decode (readPoint m (pointSlot r i).base)

def Canonical (r : Region) (m : Arm64.Memory) (n : Nat) :=
  ∀ i, i < n → Crypto.BlsG1Neg.Valid (readPoint m (pointSlot r i).base)

def Curve (r : Region) (m : Arm64.Memory) (n : Nat) :=
  ∀ i, i < n → onCurve (cells r m i)

def factors (r : Region) (m : Arm64.Memory) (i : Nat) : Fr :=
  Crypto.Kzg.FrInverse.decodeValue (Crypto.Kzg.Fft.cells r m i)

def asVector {α : Type} (k : Nat) (a : Nat → α) : Vector α (2^k) :=
  Vector.ofFn fun i => a i.val

def Output (k : Nat) (src : Nat → Point) (roots : Nat → Fr) (dest : Nat → Point) :=
  let result := reference (asVector k src).toArray (asVector k roots).toArray
  result.size = 2^k ∧ ∀ i : Index k, onCurve (dest i.val) ∧
    ∃ p, result[i.val]? = some p ∧ G1.projectiveEq (dest i.val) p = true

variable {m t : Arm64.Memory} {p q : Address} {r : Region} {k : Nat}

theorem output_of_layer {src dest : Nat → Point} {roots : Nat → Fr}
    (h : Layer src roots (2^k) 0 k dest) : Output k src roots dest := by
  unfold Output
  dsimp only
  rw [← terminal src roots _ _ (by intro i; simp [asVector]) (by intro i; simp [asVector])]
  refine ⟨Vector.size_toArray _,?_⟩
  intro i
  have match' := h i i.isLt
  rw [last_slot src roots i] at match'
  exact ⟨match'.actual,_,getElem?_pos _ _ (by rw [Vector.size_toArray]; exact i.isLt),match'.projective⟩

theorem point_of_words (eq : ∀ j, j < 18 →
    m.read64 (p + BitVec.ofNat 64 (8*j)) = t.read64 (q + BitVec.ofNat 64 (8*j))) :
    readPoint m p = readPoint t q := by
  have word (b i : Nat) (h : b+i < 18) :
      m.read64 (p + BitVec.ofNat 64 (8*b) + BitVec.ofNat 64 (8*i)) =
      t.read64 (q + BitVec.ofNat 64 (8*b) + BitVec.ofNat 64 (8*i)) := by
    simpa only [Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc] using eq (b+i) h
  have six (b : Nat) (h : b+6 ≤ 18) :
      readWords m (p + BitVec.ofNat 64 (8*b)) = readWords t (q + BitVec.ofNat 64 (8*b)) := by
    have first := word b 0 (by omega)
    simp only [Nat.mul_zero,BitVec.add_zero] at first
    unfold readWords
    erw [first,word b 1 (by omega),word b 2 (by omega),word b 3 (by omega),
      word b 4 (by omega),word b 5 (by omega)]
    rfl
  have first := six 0 (by decide)
  simp only [Nat.mul_zero,BitVec.add_zero] at first
  unfold readPoint
  erw [first,six 6 (by decide),six 12 (by decide)]

theorem point_of_bytes (eq : ∀ j, j < 144 →
    m.read8 (p + BitVec.ofNat 64 j) = t.read8 (q + BitVec.ofNat 64 j)) :
    readPoint m p = readPoint t q := by
  apply point_of_words
  intro i hi
  have same (j : Nat) (hj : j < 8) :
      m.read8 (p + BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 j) =
      t.read8 (q + BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 j) := by
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using eq (8*i+j) (by omega)
  unfold Arm64.Memory.read64
  rw [same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide),
    same 4 (by decide),same 5 (by decide),same 6 (by decide),same 7 (by decide)]

def Reversed (r : Region) (m t : Arm64.Memory) (k : Nat) : Prop :=
  entries (bits := k) (stride := 144) r.base t.read8 =
    Crypto.KzgBitReversal.reference (entries r.base m.read8)

theorem Reversed.read (h : Reversed r m t k) (i : Index k) :
    readPoint t (pointSlot r i).base = readPoint m (pointSlot r (reversed k i)).base := by
  apply point_of_bytes
  intro j hj
  have e : t.read8 (address r.base i (⟨j,hj⟩ : Fin 144)) =
      m.read8 (address r.base (reversed k i) (⟨j,hj⟩ : Fin 144)) :=
    congrFun (congrFun h i) ⟨j,hj⟩
  simpa only [pointSlot,Crypto.HMACSHA256.regionSlice,address,offset,Nat.mul_comm 144,
    BitVec.ofNat_add,BitVec.add_assoc] using e

theorem Reversed.start (h : Reversed r m t k) (valid : Canonical r m (2^k))
    (curve : Curve r m (2^k)) (roots : Nat → Fr) :
    Canonical r t (2^k) ∧ Layer (cells r m) roots (2^k) k 0 (cells r t) := by
  constructor
  · intro i hi
    rw [h.read ⟨i,hi⟩]
    exact valid _ (reversed k ⟨i,hi⟩).isLt
  · intro i hi
    rw [first_slot _ _ k ⟨i,hi⟩,cells,h.read ⟨i,hi⟩]
    have c := curve _ (reversed k ⟨i,hi⟩).isLt
    exact ⟨c,c,rfl⟩

#print axioms Reversed.start
#print axioms output_of_layer
end Crypto.Kzg.G1Fft
