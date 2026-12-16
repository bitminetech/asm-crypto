import Proofs.BlsG2Mul.Curve
import Proofs.BlsG2Double.Representation
import Proofs.BlsG2Add.MemoryPlan

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Crypto.BlsG2Mul
open EthLib.Cryptography.Bls (G1 G2 Fp2)
open Crypto.BlsG2Double (readPoint pointValue pointRegion coordinates decode bytes_value)
open Crypto.BlsFp6Mul (toFp2 fromFp2 toFp fromFp fromFp_toFp reduced)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.Poly1305 (Word)
open Arm64 (Memory)

private theorem decode_encoded_coordinate (x : Fp2) :
    toFp2 (fromFp2 x) = x := by
  have scalar (a : EthLib.Cryptography.Bls.Fp) : toFp (fromFp a) = a := by
    generalize eq : toFp (fromFp a) = b
    have same : fromFp b = fromFp a :=
      (congrArg fromFp eq).symm.trans ((fromFp_toFp _).trans (Nat.mod_eq_of_lt a.lt))
    have limbs : b.limbs = a.limbs :=
      EthLib.Cryptography.Montgomery.Limbs.val_injective same
    cases a
    cases b
    cases limbs
    rfl
  rcases x with ⟨a, b⟩
  change (⟨toFp (fromFp a), toFp (fromFp b)⟩ : Fp2) = ⟨a, b⟩
  rw [scalar, scalar]

def Holds (m : Memory) (p : Word) (q : G2) := pointValue m p = coordinates q

def Canonical (m : Memory) (p : Word) :=
  ∀ i : Fin 3, reduced (readFp2 m (p + BitVec.ofNat 64 (96*i.val))).values

variable {m n : Memory} {p : Word} {q : G2}

theorem Holds.decode_eq (h : Holds m p q) : decode (readPoint m p) = q := by
  have h' := h
  unfold Holds pointValue coordinates at h'
  obtain ⟨x,y,z⟩ := Prod.mk.inj h' |>.imp_right Prod.mk.inj
  simp only [decode,readPoint,bytes_value,x,y,z,decode_encoded_coordinate]

theorem Holds.canonical (h : Holds m p q) : Canonical m p := by
  have red (a : Fp2) : reduced (fromFp2 a) := ⟨a.c0.lt,a.c1.lt⟩
  unfold Holds pointValue coordinates at h
  obtain ⟨x,y,z⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  intro i
  fin_cases i
  · change reduced (readFp2 m (p + 0#64)).values
    rw [BitVec.add_zero,x]
    exact red _
  · change reduced (readFp2 m (p + 96#64)).values
    rw [y]
    exact red _
  · change reduced (readFp2 m (p + 192#64)).values
    rw [z]
    exact red _

theorem Canonical.holds (h : Canonical m p) : Holds m p (decode (readPoint m p)) := by
  let l : BlsG2Double.Layout := ⟨p,p,p,pointRegion p⟩
  have valid := BlsG2Double.input_canonical l m h
  exact (BlsG2Double.point_value m p).trans (BlsG2Double.decode_coordinates _ valid).symm

theorem Holds.preserve (h : Holds m p q) (v : (pointRegion p).Valid)
    (cells : ∀ addr, (pointRegion p).Contains addr → n.cells addr = m.cells addr) : Holds n p q := by
  have same (i : Fin 3) : readFp2 n (p + BitVec.ofNat 64 (96*i.val)) =
      readFp2 m (p + BitVec.ofNat 64 (96*i.val)) := by
    have fits : (96 : Nat)*i.val + 96 ≤ (pointRegion p).bytes := by
      change _ ≤ 288
      have := i.isLt
      omega
    apply fp2_bytes_agree _ _ (slice_valid _ _ _ v fits (by decide : 0 < 96))
    intro x hit
    exact cells _ (slice_inside _ _ _ v fits (by decide) x hit)
  have x : readFp2 n (p + 0#64) = readFp2 m (p + 0#64) := same 0
  rw [BitVec.add_zero] at x
  have y : readFp2 n (p + 96#64) = readFp2 m (p + 96#64) := same 1
  have z : readFp2 n (p + 192#64) = readFp2 m (p + 192#64) := same 2
  unfold Holds pointValue
  rw [x,y,z]
  exact h

theorem Holds.double (h : Holds m p q) {d : Word}
    (out : pointValue n d = BlsG2Double.reference (readPoint m p)) :
    Holds n d q.double := by
  rw [BlsG2Double.reference,h.decode_eq] at out
  exact out

theorem Holds.add (h : Holds m p q) {a d : Word} {r : G2} (k : Holds m a r)
    (out : pointValue n d = BlsG2Add.reference (readPoint m p) (readPoint m a)) :
    Holds n d (G1.add q r) := by
  rw [BlsG2Add.reference,h.decode_eq,k.decode_eq] at out
  exact out

end Crypto.BlsG2Mul
